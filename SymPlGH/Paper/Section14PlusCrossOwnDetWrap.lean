module

public import SymPlGH.Paper.Section14PlusWrapOwnLift
public import SymPlGH.Paper.Section14PlusDetachedCrossLaws
public import SymPlGH.Paper.Section14PlusDetachedCrossLevels

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (r : Record)
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐎" => outPC T P.X 𝐖
local notation "𝐀" => Section14Composite.Piece P
local notation "𝐅" w:arg => wordPerm T.σ (List.map P.X.letterOf w)
local notation "𝐨" => (fun a : Term Letter 𝐀 => outPC T P.X 𝐖 (flatten Cat r.program a))

local notation "𝐁" => blocksW Cat r.program
local notation "𝐃" b:arg => flatten Cat r.program (Disc.term 𝐊 b)

variable (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
  (hW : Cat.WordsListed r.program) (s : Bool) (D : Disc Letter 𝐀)

/-- The length of a prefix of complete blocks in the original cup. -/
theorem crossOwn_blocks_length (rs : List (ℕ × Bool)) (h : ∀ q ∈ rs, q.1 < r.program.length) :
    (𝐁 rs).length = (rs.map fun q => (oflat Cat r.program q.1 q.2).length).sum := by
  induction rs with
  | nil => rfl
  | cons q rs ih =>
    rw [blocksW_cons, List.length_append, ih (fun u hu => h u (List.mem_cons_of_mem _ hu)),
      List.map_cons, List.sum_cons]
    have he := portWordAt_flatAddr Cat r.program (h q List.mem_cons_self) q.2
    simp only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil, blockPort, he]

theorem crossOwn_blocks_split (rs : List (ℕ × Bool)) (j : ℕ) :
    𝐁 (rs.take j) ++ 𝐁 (rs.drop j) = 𝐁 rs := by
  rw [blocksW, blocksW, blocksW, PlusCatalogue.pws, PlusCatalogue.pws,
    ← List.flatMap_append, ← List.map_append, List.take_append_drop, PlusCatalogue.pws]

include hσ hW

/-- The two arms conjugate the output by the permutation of the uncut word. -/
theorem crossOwn_out (rs : List (ℕ × Bool)) :
    𝐎 (𝐃 (crossWraps Cat r.program s rs D)) = (𝐅 (𝐁 rs))⁻¹ * 𝐎 (𝐃 D) * 𝐅 (𝐁 rs) := by
  induction rs with
  | nil => simp [crossWraps, blocksW, PlusCatalogue.pws]
  | cons q rs ih =>
    have hX := pws_listedW Cat r.program hW [blockPort Cat r.program q]
    rw [crossWraps_cons, crossWrap_out hσ hX, ih, blocksW_cons, List.map_append,
      wordPerm_append, mul_inv_rev]
    simp only [mul_assoc]

private theorem crossOwn_step (q : ℕ × Bool) (p : List Step) (l : H) :
    tLift 𝐨 ((crossWrap Cat r.program s [q] D).term 𝐊)
      ([Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ p) l =
      tLift 𝐨 (D.term 𝐊) p (𝐅 (Cat.pws r.program [q]) * l) := by
  have hX := pws_listedW Cat r.program hW [q]
  change tLift 𝐨 (D.term 𝐊) p (permLift (𝐨 (.ident (dualStr 𝐊 (Cat.pws r.program [q])))) l) = _
  exact congrArg (tLift 𝐨 (D.term 𝐊) p) (crossWrap_lift hσ hX l)

/-- Reading a subtree through all the intervening wraps. -/
theorem crossOwn_inner (rs : List (ℕ × Bool)) (p : List Step) (l : H) :
    tLift 𝐨 ((crossWraps Cat r.program s rs D).term 𝐊) (p36WrapSteps rs.length ++ p) l =
      tLift 𝐨 (D.term 𝐊) p (𝐅 (𝐁 rs) * l) := by
  induction rs generalizing l with
  | nil => simp [crossWraps, p36WrapSteps, blocksW, PlusCatalogue.pws]
  | cons q rs ih =>
    rw [crossWraps_cons, List.length_cons, p36WrapSteps, List.append_assoc,
      crossOwn_step Cat r T hσ hW, ih, blocksW_cons, List.map_append, wordPerm_append, mul_assoc]

/-- The station at a block includes exactly the preceding blocks. -/
theorem crossOwn_prefix (rs : List (ℕ × Bool)) (k : ℕ) (hk : k ≤ rs.length) (l : H) :
    tLift 𝐨 ((crossWraps Cat r.program s rs D).term 𝐊) (p36WrapSteps k) l =
      𝐅 (𝐁 (rs.take k)) * l := by
  induction k generalizing rs l with
  | zero => simp [p36WrapSteps, tLift_nil, blocksW, PlusCatalogue.pws]
  | succ k ih =>
    cases rs with
    | nil => simp at hk
    | cons q rs =>
      rw [crossWraps_cons, p36WrapSteps, crossOwn_step Cat r T hσ hW, ih rs (by simpa using hk),
        List.take_succ_cons, blocksW_cons, List.map_append, wordPerm_append, mul_assoc]


end SymPlGH.Paper.Section14Record
