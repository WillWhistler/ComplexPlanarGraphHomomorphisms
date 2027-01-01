module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntDet
public import SymPlGH.Paper.Section14PlusDiscFamilyEntCrossLeft

/-! # The crossing and the final identities above a detached subtree -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {U : ℕ × ℕ → Prop} {Δr : Disc Letter (Section14Composite.Piece P)}
  {s : Bool} {Y : List (ℕ × Bool)} {tm : CExpr P.R.signature} {ot oC oI : ℕ} {lT : H}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (plusKinds Cat r.program))
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐒" => Record.EntSim Cat K r leg cands ext extMap T 𝐢 𝐨 P.X
local notation "𝐘" => (Cat.pws r.program Y).map P.X.letterOf
local notation "𝐂" => Cat.crossLeft r.program s false Y
local notation "𝐈" => Cat.idPorts r.program Y

/-- For an indexed letter, the output of the tree map provides the entry
even when the output address was originally unmarked. -/
theorem Record.entSim_detFront
    (hJ : 𝐒 (detEntU 𝐖 U tm ot) Δr tm ot lT)
    (hσc : ∀ s b, T.σ (P.X.letterOf (Cat.colourLetter s b)) = 1)
    (hps : ∀ q ∈ Y.reverse, q.1 < Cat.n1 r.program)
    (hout : outLettersC P.X 𝐖 tm = 𝐘)
    (hlmCL : ∀ x : ℕ × ℕ, U x → oC ≤ x.1 → x.1 < oC + leafCount 𝐂 →
      ∃ g z, crossLeftIdx Cat r.program s false Y.reverse oC x = some g ∧
        (runTgt 𝐖 tm ot)[g]? = some z ∧ 𝐌 x = 𝐌 z.1)
    (hlmIY : ∀ x : ℕ × ℕ, U x → oI ≤ x.1 → x.1 < oI + leafCount 𝐈 →
      ∃ g z, identsLetter (portLens 𝐖 Y) (x.1 - oI) x.2 = some g ∧
        (runTgt 𝐖 tm ot)[g]? = some z ∧ 𝐌 x = 𝐌 z.1) :
    𝐒 U Δr 𝐂 oC lT ∧ 𝐒 U Δr 𝐈 oI lT := by
  have lift : ∀ (g : ℕ) (z : (ℕ × ℕ) × Bool) (a : Fin RT.letters),
      (runTgt 𝐖 tm ot)[g]? = some z →
      (T.word 𝐘 (leftLift T.σ 𝐘 lT))[g]? = some a →
      ∃ b, LeafEntry T 𝐢 𝐨 P.X 𝐖 1 𝐜𝐃 0 (𝐌 z.1) b ∧ RT.letterSort b = RT.letterSort a := by
    intro g z a hz ha
    apply hJ z.1 a (.inr (List.mem_map.mpr ⟨z, List.mem_of_getElem? hz, rfl⟩))
    apply leafEntry_tgt (fun _ => rfl) lT tm ot g
    · rw [hz]; rfl
    · rw [hout]
      exact ha
  constructor
  · intro x a hu he
    obtain ⟨hx, hy, -⟩ := entMark_isLetter he
    obtain ⟨g, z, hg, hz, hm⟩ := hlmCL x hu hx hy
    rw [hm]
    exact lift g z a hz (entCrossLeft_entry hσc hps he hg)
  · intro x a hu he
    obtain ⟨hx, hy, -⟩ := entMark_isLetter he
    obtain ⟨g, z, hg, hz, hm⟩ := hlmIY x hu hx hy
    obtain ⟨j, hpos, ha⟩ := idPorts_entry Cat r.program he
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hpos
    obtain ⟨_, _, hi⟩ := idPorts_tgt_idx _ _ _ _ hp
    rw [hi, Option.some.injEq] at hg
    subst j
    rw [hm]
    exact lift g z a hz ha


end SymPlGH.Paper.Section14Record
