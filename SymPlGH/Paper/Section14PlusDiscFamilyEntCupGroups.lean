module

public import SymPlGH.Paper.Section14PlusDiscEntCupNode
public import SymPlGH.Paper.Section14PlusDiscCupRead
public import SymPlGH.Paper.Section14PlusDiscFamilyEntBlockRead

/-! # Typed readings of a cup written as a sequence of nested blocks -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {act : H → RT.Perms → RT.Perms} {U : ℕ × ℕ → Prop} {Δr : Disc Letter (Section14Composite.Piece P)}
  {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop} {dimE : ℕ → ℕ} {wk : ℕ → Word} {m₀ : ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term 𝐊)
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐄𝐒" => Record.EntSim Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr
local notation "𝐄𝐈" => Record.EntInv Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr


variable (hσ : ∀ y : Letter, T.σ (P.X.letterOf (dualLetter y)) = (T.σ (P.X.letterOf y))⁻¹)
  (hdualL : ∀ (m : H) (y : Letter),
    T.lo (T.σ (P.X.letterOf y) * m) (P.X.letterOf (dualLetter y)) = RT.dual (T.lo m (P.X.letterOf y)))
  (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
include hσ hdualL hds


/-- At the block containing the current letter, the lift is advanced by the
permutation of all preceding blocks. The letter map uses the same offset. -/
theorem Record.entSim_cupBlocks {p0 : ℕ × Bool} {Xs : List Word} (hw : portWordAt (𝐖) p0 = Xs.flatten)
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)} {E' : List LetterEntry}
    (hF : FamDiscAt Δr Pth F)
    (hroot : ∀ e ∈ E', ∃ e0 ∈ 𝐄, e0.1 ++ e0.2.2.1 = Pth ++ (e.1 ++ e.2.2.1) ∧
       e0.2.1 = e.2.1 ∧ e0.2.2.2 = e.2.2.2)
    {o iD vbD : ℕ} {l lD : H}
    (hD : PosAtL 𝐎 1 (𝐜𝐃) (𝐅 F) (compressedBase (𝐜𝐃) Pth 0) iD vbD lD)
    (hp : ∀ j < Xs.length, Cat.Listed (Xs.getD j []) ∧ ∃ e ∈ E',
      e.2.2.2 = (o, .cup (Xs.getD j []).length (((Xs.take j).map List.length).sum)) ∧
      (F.term 𝐊).sub (e.1 ++ e.2.2.1) = some (.atom ((𝐊).cup (Xs.getD j []))) ∧
      tLift (fun s => 𝐎 (flatten Cat r.program s)) (F.term 𝐊) (e.1 ++ e.2.2.1) lD =
        wordPerm T.σ ((Xs.take j).flatten.map P.X.letterOf) * l) :
    𝐄𝐒 (.cup p0) o l := by
  intro x a hx ha
  obtain ⟨j, b, hidx, hb, hs⟩ := cupPorts_entry Cat r.program hσ hdualL hds (ps := [p0]) ha
  simp only [cupGroupLens, List.map_cons, List.map_nil, cupGroupIndex] at hidx
  split_ifs at hidx with hc
  cases hidx
  obtain ⟨hxo, hxl⟩ := hc
  rw [hw] at hxl
  have hb' : (T.word (Xs.flatten.map P.X.letterOf) l)[x.2]? = some b := by
    simpa [PlusCatalogue.pws, hw] using hb
  obtain ⟨j0, hj0, hlo, hhi⟩ := blocks_locate Xs x.2 hxl
  obtain ⟨hw', e', he', hk', ha', hlift⟩ := hp j0 hj0
  have hbj := block_word_get T P.X.letterOf Xs l hj0 hlo hhi hb'
  obtain ⟨e0, he0, hp0, -, hk0⟩ := hroot e' he'
  have hc' : compressedSub (𝐜𝐃) Pth = some (𝐅 F) := compressedSub_flatten (FamDiscAt.sub hF)
  obtain ⟨i', vb', hxD⟩ := posAtL_flatten_sub _ _ _ _ _ _ _ hD ha'
  rw [hlift] at hxD
  have hbase : compressedBase (𝐜𝐃) (e0.1 ++ e0.2.2.1) 0 =
      compressedBase (𝐅 F) (e'.1 ++ e'.2.2.1) (compressedBase (𝐜𝐃) Pth 0) := by
    rw [hp0]
    exact compressedBase_append_of _ _ _ _ _ hc'
  rw [← hbase] at hxD
  obtain ⟨p, w, q, o0, k0⟩ := e0
  rw [hk'] at hk0
  simp only [Prod.mk.injEq] at hk0
  obtain ⟨rfl, rfl⟩ := hk0
  refine ⟨b, ?_, hs⟩
  have hx' : x = (_, x.2) := Prod.ext hxo rfl
  rw [hx', letterMapD'_cup_apart (extMap := extMap) (cD := 𝐜𝐃) hext hap he0 rfl hlo hhi]
  exact cupSlot_entry hσ hw' hxD hbj

end SymPlGH.Paper.Section14Record
