module

public import SymPlGH.Paper.Section14PlusWrapOwnRotMap
public import SymPlGH.Paper.Section14PlusCrossEntryIH
public import SymPlGH.Paper.Section14PlusDiscFamilyRotPlaced

/-! The new and the carried crossing entries of a rotated map. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐊" => plusKinds Cat ws
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐀" => Section14Composite.Piece P
local notation "𝐅" => (fun w : Word => wordPerm T.σ (w.map P.X.letterOf))
local notation "𝐨" => (fun a : Term Letter 𝐀 => outPC T P.X 𝐖 (flatten Cat ws a))


local notation "𝐎" => outPC T P.X 𝐖


local notation "𝐗" it:arg => WordNode.dualWord (discLetters Cat ws [it])

variable (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
  (hW : Cat.WordsListed ws)

include hσ in
/-- From the outside inward, each port of a nested cup accounts for two
leaves before the next cup, and contributes its forward permutation. -/
private theorem crossOwn_cupPorts {F : ℕ → ℕ → H → Prop}
    {cT : CExpr P.R.signature} {ρ : H}
    (hcup : ∀ {p o i v l}, PosAtL 𝐎 ρ cT (.cup p) o i v l → F o 0 l)
    {ps : List (ℕ × Bool)} {o i v : ℕ} {l : H}
    (hp : PosAtL 𝐎 ρ cT (Cat.cupPorts ws ps) o i v l)
    (t : ℕ) (ht : t < ps.length) :
    F (o + 2*t) 0 (permLift (𝐅 (Cat.pws ws (ps.take t)))⁻¹ l) := by
  induction t generalizing ps o i v l with
  | zero =>
    simp only [List.take_zero, PlusCatalogue.pws, List.flatMap_nil, List.map_nil, wordPerm,
      permLift, inv_one, one_mul, Nat.mul_zero, Nat.add_zero]
    cases ps with
    | nil => simp at ht
    | cons p ps =>
      cases ps with
      | nil => exact hcup hp
      | cons q qs => exact hcup hp.compL
  | succ t ih =>
    cases ps with
    | nil => simp at ht
    | cons p ps =>
      cases ps with
      | nil => simp at ht
      | cons q qs =>
        have he : 𝐎 (.identity (p.1, !p.2)) = (𝐅 (portWordAt 𝐖 p))⁻¹ := by
          change 𝐅 (portWordAt 𝐖 (p.1, !p.2)) = _
          rw [portWordAt_flip]
          exact rotOut_dual T P.X hσ _
        simp only [PlusCatalogue.cupPorts] at hp
        have h := hp.compR.tens_r.tens_l
        rw [he] at h
        have h' := ih (ps := q :: qs) h (by simpa using ht)
        rw [show o + 2 * (t + 1) = o + 1 + 1 + 2 * t by omega]
        simpa only [List.take_succ_cons, PlusCatalogue.pws, List.flatMap_cons, List.map_append,
          wordPerm_append, permLift, inv_inv, mul_assoc, leafCount] using h'


variable {K : RecordKit} {r : Record}

local notation "𝐕" => rotPorts Cat ws c₁
local notation "𝐐" => dualPorts (Cat.ports ws c₁)
local notation "𝐃" => rotDisc' Cat ws oR oL ss c₁ c₂ dJ

include hσ hW in
/-- For a nonempty word, a wrap of a rotated map comes from a genuine
dual port. Its station is the lift of that port in the original nested cup. -/
theorem crossOwn_rotPort (oR oL : Option (Section14Composite.RotSide P))
    (ss : List (Option (Section14Composite.RotSide P) × Option (Section14Composite.RotSide P))) (c₁ c₂ : List Item)
    {dJ : Disc Letter 𝐀} {F : ℕ → ℕ → H → Prop}
    {cT : CExpr P.R.signature} {ρ l : H} {o i v : ℕ}
    (hcup : ∀ {p o i v l}, PosAtL 𝐎 ρ cT (.cup p) o i v l → F o 0 l)
    (hp : PosAtL 𝐎 ρ cT (Cat.cupPorts ws 𝐐) o i v l)
    (t : ℕ) (ht : t < 𝐕.length) (hne : Cat.pws ws [𝐕.getD t (0, false)] ≠ []) :
    F (o + 2*t) 0 (tLift 𝐨 (𝐃.term 𝐊) (rotWrapPath oR oL ss t) l) := by
  have hv : 𝐕 = 𝐐 := by
    unfold rotPorts at ht hne ⊢
    cases hq : 𝐐 with
    | nil =>
      rw [hq] at ht hne
      change t < 1 at ht
      have : t = 0 := by omega
      simp [this, PlusCatalogue.pws, word_emptyPort] at hne
    | cons => rfl
  have ht' : t < 𝐐.length := by rw [← hv]; exact ht
  have hc := crossOwn_cupPorts hσ hcup hp t ht'
  rw [← hv] at hc
  obtain ⟨q,δ,hd⟩ := rotPlaced_path Cat ws oR oL ss c₁ c₂ dJ ht'
  have ha := bandRow_tLift_sub (Cat := Cat) (ws := ws) (T := T) (hd.sub (K := 𝐊)) [] l
  rw [List.append_nil, tLift_nil] at ha
  have hsplit : 𝐕 = 𝐕.take t ++ 𝐕[t] :: 𝐕.drop (t+1) := by
    rw [← List.drop_eq_getElem_cons ht, List.take_append_drop]
  have hpath : rotWrapPath oR oL ss t = Step.compL :: rotEdgePath oR oL ss (𝐕.take t) := by
    simp only [rotWrapPath, rotEdgePath, List.length_take, Nat.min_eq_left ht.le, List.cons_append,
      List.nil_append]
  rw [ha, hpath]
  change F _ _ (wireLift 𝐎 (flatten Cat ws ((rotMidDisc Cat ws oR oL ss 𝐕 dJ).term 𝐊))
    (rotEdgePath oR oL ss (𝐕.take t)) l)
  rw [rotLift_edge T Cat ws oR oL hσ hW ss dJ hsplit l]
  exact hc

local notation "𝐤" => plusKinds Cat r.program
local notation "𝐨'" => outPC T P.X (Cat.plusProgram r.program)
local notation "𝐦" => Record.CrossEntryLift Cat K r T

/-- The crossings of the middle child and of each successive port in a rotated map. -/
theorem Record.CrossEntryLift.rotMap
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hW : Cat.WordsListed r.program)
    (oR oL : Option (Section14Composite.RotSide P))
    (ss : List (Option (Section14Composite.RotSide P) × Option (Section14Composite.RotSide P))) (c₁ c₂ : List Item)
    {dJ : Disc Letter 𝐀} {es : List GeomEntry} {l : H} {o i v : ℕ}
    (hp : PosAtL 𝐨' 1 (Record.plusD Cat K r)
      (Cat.cupPorts r.program (dualPorts (Cat.ports r.program c₁))) o i v l)
    (hold : 𝐦 (dJ.term 𝐤) es (permLift (𝐨' (Cat.idPorts r.program (Cat.ports r.program c₁))) l)) :
    𝐦 ((rotDisc' Cat r.program oR oL ss c₁ c₂ dJ).term 𝐤)
      (rotMapE' Cat r.program oR oL ss c₁ o es) l := by
  intro e he hne
  rcases List.mem_append.mp he with he | he
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    dsimp only
    rw [bandKeyStart_ownKey]
    exact crossOwn_rotPort hσ hW oR oL ss c₁ c₂ (dJ := dJ)
      (F := bandTLift Cat K r T) (fun h => bandTLift.zero h) hp t (List.mem_range.mp ht) hne
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    let row := bandRow a.1 (bandKeyStart Cat K r a.2.2).1 (bandKeyStart Cat K r a.2.2).2
    have hl := BandRowLift.rotMap hσ hW oR oL ss c₁ c₂ (F := bandTLift Cat K r T)
      (dJ := dJ) (cs := [row]) (l := l) (by
        intro c hc
        obtain rfl := List.mem_singleton.mp hc
        exact hold a ha hne)
    exact hl (rotInnerPath oR oL ss (rotPorts Cat r.program c₁).length ++ row.1, row.2) List.mem_cons_self


end SymPlGH.Paper.Section14Record
