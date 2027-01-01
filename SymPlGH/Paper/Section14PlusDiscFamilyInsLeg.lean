module

public import SymPlGH.Paper.Section14PlusDiscFamilyInsAgree
public import SymPlGH.Paper.Section14PlusDiscFamilyInsPlain

/-!
# Inserting a balanced cup inside an identity leg

At a letter of the first subword the remainder of the identity leg contributes
its output permutation to the lift. At a letter of the second subword the
first subword has already been passed. Both give the lift in the original leg.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic
variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d}
  {act : H → RT.Perms → RT.Perms} {X : CompressedExpansion R₀.signature} {ws : WordProgram}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐢" => inPC T X ws
local notation "𝐨" => outPC T X ws
local notation "𝐭" => topCL code act 𝐢 𝐨
local notation "𝐬" => srcMoves T code act 𝐢 𝐨 X ws
local notation "𝐡" => InsAgree T code act X ws
local notation "𝐏" => wordPerm T.σ
local notation "𝐋" => inLettersC X ws

private theorem insLeg_move {f : CExpr R₀.signature} (g : CExpr R₀.signature)
    (hact : ∀ t, act t 1 = 1) (hf : OccFree f = true) (nf : nVars f = 0)
    (l : H) (vb : ℕ) (y : List (Fin d)) (j : ℕ) (hj : j < inLen ws f) :
    movesPerm (𝐬 l (.tensor f g) vb y j) =
      moveAtOpt (𝐭 g ((y.drop vb).take (nVars g)) l)
        (T.word (𝐋 f) (permLift (𝐢 f) (permLift (𝐨 g) l)))[j]? := by
  rw [movesPerm_srcMoves_tensor T code act 𝐢 𝐨 X ws l _ _ vb y j hj,
    movesPerm_srcMoves_occFree T code act 𝐢 𝐨 X ws hact f hf, one_mul,
    armMove, nf, Nat.add_zero]

private theorem insLeg_left (T : LiftedLetters RT R₀.letters H)
    (u v : List (Fin R₀.letters)) (a l : H) {j : ℕ} (hj : j < u.length) :
    (T.word (u ++ v) (permLift (𝐏 (u ++ v)) (permLift a l)))[j]? =
      (T.word u (permLift (𝐏 u) (permLift (a * 𝐏 v) l)))[j]? := by
  simpa only [List.nil_append, List.length_nil, Nat.zero_add, permLift_mul]
    using rotArm_letter T [] u v (permLift a l) hj

private theorem insLeg_right (T : LiftedLetters RT R₀.letters H)
    (u v : List (Fin R₀.letters)) (a l : H) {j : ℕ} (hj : j < v.length) :
    (T.word (u ++ v) (permLift (𝐏 (u ++ v)) (permLift a l)))[u.length+j]? =
      (T.word v (permLift (𝐏 v) (permLift a l)))[j]? := by
  simpa only [List.append_nil, wordPerm_nil, permLift_mul, mul_one]
    using rotArm_letter T u v [] (permLift a l) hj

theorem InsAgree.leg {w u v cup b : CExpr R₀.signature}
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hin : 𝐋 w = 𝐋 u ++ 𝐋 v)
    (iw : 𝐢 w = 𝐨 w) (iu : 𝐢 u = 𝐨 u) (iv : 𝐢 v = 𝐨 v)
    (hci : 𝐋 cup = []) (hco : 𝐨 cup = 1)
    (hw : OccFree w = true) (hu : OccFree u = true) (hv : OccFree v = true)
    (hc : OccFree cup = true)
    (nw : nVars w = 0) (nu : nVars u = 0) (nv : nVars v = 0) (nc : nVars cup = 0) :
    𝐡 (.tensor w b) (.tensor u (.tensor cup (.tensor v b))) := by
  have ic : 𝐢 cup = 𝐨 cup := by rw [inPC, hci, wordPerm_nil, hco]
  have hlen : inLen ws w = inLen ws u + inLen ws v := by
    rw [← length_inLettersC X, hin, List.length_append, length_inLettersC, length_inLettersC]
  have clen : inLen ws cup = 0 := by rw [← length_inLettersC X, hci, List.length_nil]
  constructor
  · simp only [inLettersC, hin, hci, List.nil_append, List.append_assoc]
  · simp only [outPC_tensor, hco, mul_one, ← iw, ← iu, ← iv, inPC, hin, wordPerm_append, mul_assoc]
  · simp only [CExpr.varKinds, List.length_eq_zero_iff.mp nw, List.length_eq_zero_iff.mp nu,
      List.length_eq_zero_iff.mp nv, List.length_eq_zero_iff.mp nc, List.nil_append]
  · intro y l
    simp only [topCL_tensor_free_left code act 𝐢 𝐨 hone hact w _ hw iw,
      topCL_tensor_free_left code act 𝐢 𝐨 hone hact u _ hu iu,
      topCL_tensor_free_left code act 𝐢 𝐨 hone hact cup _ hc ic,
      topCL_tensor_free_left code act 𝐢 𝐨 hone hact v _ hv iv, EvenProg.nVars_tensor,
      nw, nu, nc, nv, Nat.zero_add, List.drop_zero]
  · intro l vb y j _
    by_cases hju : j < inLen ws u
    · have hjw : j < inLen ws w := by omega
      rw [insLeg_move _ hact hw nw l vb y j hjw, insLeg_move _ hact hu nu l vb y j hju,
        topCL_tensor_free_left code act 𝐢 𝐨 hone hact cup _ hc ic,
        topCL_tensor_free_left code act 𝐢 𝐨 hone hact v _ hv iv,
        outPC_tensor, outPC_tensor, hco, mul_one, ← iv]
      simp only [EvenProg.nVars_tensor, nc, nv, Nat.zero_add, List.drop_zero, inPC, hin]
      exact congrArg _ (insLeg_left T _ _ _ _ (by rwa [length_inLettersC]))
    conv_rhs =>
      rw [srcMoves, ite_eq_right hju, srcMoves, clen, ite_eq_right (by omega),
        nu, nc, Nat.add_zero, Nat.sub_zero]
    by_cases hjw : j < inLen ws w
    · have hjv : j - inLen ws u < inLen ws v := by omega
      rw [insLeg_move _ hact hw nw l vb y j hjw, insLeg_move _ hact hv nv l vb y _ hjv]
      simp only [inPC, hin]
      have he := insLeg_right T (𝐋 u) (𝐋 v) (𝐨 b) l (j := j - inLen ws u)
        (by rwa [length_inLettersC])
      rw [length_inLettersC, Nat.add_sub_of_le (Nat.le_of_not_gt hju)] at he
      rw [he]
    · have hjv : ¬ j - inLen ws u < inLen ws v := by omega
      rw [srcMoves, ite_eq_right hjw, srcMoves,
        ite_eq_right hjv, nw, nv, hlen, Nat.sub_sub]

end Generic

section Actual
set_option quotPrecheck false
set_option hygiene false
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P)
  (ws : WordProgram) {H : Type} [Group H] {d : ℕ} {RT : RecordDatum P.L} {T : LiftedLetters RT P.R.letters H}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}

local notation "𝐈" w:arg => Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)
local notation "𝐂" w:arg => Cat.cupPorts ws (Section14Composite.leafPorts Cat ws w)

/-- The cup and both identity pieces can be read directly from the program. -/
theorem InsAgree.legAtNoList (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (Y w : Word) (n : ℕ) (b : CExpr P.R.signature) :
    InsAgree T code act P.X (Cat.plusProgram ws) (.tensor (𝐈 w) b)
      (.tensor (𝐈 (w.take n)) (.tensor (𝐂 Y) (.tensor (𝐈 (w.drop n)) b))) := by
  obtain ⟨nw, hw, iw⟩ := ins_id_plain Cat ws T w
  obtain ⟨nu, hu, iu⟩ := ins_id_plain Cat ws T (w.take n)
  obtain ⟨nv, hv, iv⟩ := ins_id_plain Cat ws T (w.drop n)
  obtain ⟨hci, hco, nc, hc⟩ := ins_cup_plain Cat ws T hσ Y
  exact InsAgree.leg hact hone (ins_id_split Cat ws w n) iw iu iv hci hco
    hw.occFree hu.occFree hv.occFree hc.occFree (List.length_eq_zero_iff.mpr nw)
    (List.length_eq_zero_iff.mpr nu) (List.length_eq_zero_iff.mpr nv) (List.length_eq_zero_iff.mpr nc)

theorem InsAgree.legAt (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    {X : Word} (_hX : Cat.Listed X) (w : Word) (n : ℕ) (b : CExpr P.R.signature) :
    InsAgree T code act P.X (Cat.plusProgram ws) (.tensor (𝐈 w) b)
      (.tensor (𝐈 (w.take n)) (.tensor (𝐂 X) (.tensor (𝐈 (w.drop n)) b))) :=
  InsAgree.legAtNoList Cat ws hact hone hσ X w n b


end Actual

end SymPlGH.Paper.Section14Record
