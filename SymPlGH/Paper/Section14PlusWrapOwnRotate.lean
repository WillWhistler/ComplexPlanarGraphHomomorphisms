module

public import SymPlGH.Paper.Section14PlusWrapOwnRotMap
public import SymPlGH.Paper.Section14PlusDiscRotateArms
public import SymPlGH.Paper.Section14PlusDiscRotatePlaced

/-! The new and the carried cup rows in a rotation. -/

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
private theorem bandLift_cupPorts {F : ℕ → ℕ → H → Prop}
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

private theorem bandLift_ports_take (Cat : PlusCatalogue P) (ws : WordProgram)
    (c : List Item) (hall : c.all (itemIsNode ws) = true) (t : ℕ) :
    Cat.pws ws ((dualPorts (Cat.ports ws c)).take t) =
      (c.reverse.take t).flatMap fun it => 𝐗 it := by
  induction c using List.reverseRecOn generalizing t with
  | nil => simp [PlusCatalogue.ports, dualPorts, PlusCatalogue.pws]
  | append_singleton c it ih =>
    have hc : c.all (itemIsNode ws) = true := by
      rw [List.all_append, Bool.and_eq_true] at hall
      exact hall.1
    cases it with
    | wire a => simp [itemIsNode] at hall
    | node n b =>
      have he : dualPorts (Cat.ports ws (c ++ [.node n b])) =
          (Cat.flatAddr ws n, !b) :: dualPorts (Cat.ports ws c) := by
        simp [dualPorts, PlusCatalogue.ports, PlusCatalogue.itemPorts]
      rw [he]
      cases t with
      | zero => simp [PlusCatalogue.pws]
      | succ t =>
        rw [List.take_succ_cons, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.take_succ_cons, List.flatMap_cons, ← ih hc]
        have he' := portWordAt_flip (Cat.plusProgram ws) (Cat.flatAddr ws n,b)
        simp [PlusCatalogue.pws, discLetters, PlusCatalogue.ports, PlusCatalogue.itemPorts, he']

private theorem bandLift_wrapItems_sub (Cat : PlusCatalogue P) (ws : WordProgram)
    (Δ : Disc Letter 𝐀) (c : List Item) :
    FamDiscAt (wrapItems Cat ws Δ c) (p36WrapSteps c.length) Δ := by
  induction c using List.reverseRecOn with
  | nil => exact .self
  | append_singleton c it ih =>
    rw [wrapItems_snoc, List.length_append, List.length_singleton]
    exact .wrap ih

include hσ hW in
/-- The old rows of a rotation keep the lift of the middle child. Its new
rows are exactly the successive cups of the reversed list of dual ports. -/
theorem BandRowLift.rotate (c₁ c₂ : List Item)
    {F : ℕ → ℕ → H → Prop} {da : Disc Letter 𝐀} {cs : List CupRow}
    {cT : CExpr P.R.signature} {ρ l : H} {o i v : ℕ}
    (hall : c₁.all (itemIsNode ws) = true)
    (hcup : ∀ {p o i v l}, PosAtL 𝐎 ρ cT (.cup p) o i v l → F o 0 l)
    (hp : PosAtL 𝐎 ρ cT (Cat.cupPorts ws (dualPorts (Cat.ports ws c₁))) o i v l)
    (hold : BandRowLift Cat ws T F (da.term 𝐊) cs
      (permLift (𝐎 (Cat.idPorts ws (Cat.ports ws c₁))) l)) :
    BandRowLift Cat ws T F
      ((Disc.pairing (wrapItems Cat ws da c₁) [] (WordNode.dualWord (discLetters Cat ws c₁))
        (discLetters Cat ws c₂ ++ discLetters Cat ws c₁)
        ⟨.pairing, Cat.capPorts ws (Section14Composite.leafPorts Cat ws (discLetters Cat ws c₁)),
          WordNode.dualWord (discLetters Cat ws c₁) ++ discLetters Cat ws c₁, []⟩).term 𝐊)
      (cupPrefR (rotatePath c₁.length) cs ++
        (List.range c₁.length).map fun t => bandRow (rotatePath t ++ [Step.compL, Step.tens_r])
          (o + 2*t) 0) l := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    change F a.2.2.1 (bandSt a)
      (tLift 𝐨 ((wrapItems Cat ws da c₁).term 𝐊) (p36WrapSteps c₁.length ++ a.1) l)
    have hs := (bandLift_wrapItems_sub Cat ws da c₁).sub (K := 𝐊)
    rw [bandRow_tLift_sub hs, wrapItems_lift hσ hW da c₁ c₁.length le_rfl]
    rw [List.take_of_length_le (by simp)]
    have hword : 𝐅 (wrapWord Cat ws c₁) =
        (𝐎 (Cat.idPorts ws (Cat.ports ws c₁)))⁻¹ := by
      rw [wrapWord_eq_dual, outPC, (rot_idPorts_letters Cat ws _).2]
      exact rotOut_dual T P.X hσ _
    unfold wrapWord at hword
    dsimp only at hword
    rw [hword, inv_inv]
    exact hold a ha
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
    have ht' := List.mem_range.mp ht
    have hn : t < (dualPorts (Cat.ports ws c₁)).length := by
      simpa [dualPorts, ports_length_of_nodes Cat ws c₁ hall] using ht'
    have hnew := bandLift_cupPorts hσ hcup hp t hn
    rw [bandLift_ports_take Cat ws c₁ hall t] at hnew
    obtain ⟨X,d,hd⟩ := wrapItems_famDisc Cat ws da c₁ ht'
    change F (o + 2*t) 0
      (tLift 𝐨 ((wrapItems Cat ws da c₁).term 𝐊) (p36WrapSteps t ++ [Step.compL,Step.tens_r]) l)
    rw [bandRow_tLift_sub (hd.sub (K := 𝐊)), wrapItems_lift hσ hW da c₁ t ht'.le]
    exact hnew

end SymPlGH.Paper.Section14Record
