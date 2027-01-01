module

public import SymPlGH.Paper.Section14PlusDiscFamilyInsAgree

/-!
# Pairing after a front insertion

The pairing piece is arbitrary. Inserting a balanced word in one of the
two identity words changes the input of the tail. At the composite, only the
first factor contributes source moves.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion P.R.signature}
  {f g : CExpr P.R.signature}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐢" => inPC T X 𝐖
local notation "𝐨" => outPC T X 𝐖
local notation "𝐭" => topCL code act 𝐢 𝐨
local notation "𝐡" => InsAgree T code act X 𝐖
local notation "𝐈" w:arg => Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)

section
variable (Cat ws X)

private theorem insPair_idLetters : ∀ ps : List (ℕ × Bool),
    inLettersC X 𝐖 (Cat.idPorts ws ps) = (Cat.pws ws ps).map X.letterOf ∧
    outLettersC X 𝐖 (Cat.idPorts ws ps) = (Cat.pws ws ps).map X.letterOf
  | [] => by
      simp only [PlusCatalogue.idPorts, PlusCatalogue.pws, List.flatMap_nil,
        inLettersC, outLettersC, word_emptyPort, and_self]
  | [p] => by
      simp only [PlusCatalogue.idPorts, PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, inLettersC, outLettersC, and_self]
  | p :: q :: qs => by
      obtain ⟨hi, ho⟩ := insPair_idLetters (q :: qs)
      simp only [PlusCatalogue.idPorts, inLettersC, outLettersC, hi, ho, pws_cons, List.map_append,
        and_self]

variable (T)

private theorem insPair_io (w : Word) :
    𝐢 (𝐈 w) = 𝐨 (𝐈 w) := by
  rw [inPC, outPC, (insPair_idLetters Cat ws X _).1, (insPair_idLetters Cat ws X _).2]

private theorem insPair_append (w v : Word) :
    𝐨 (𝐈 (w ++ v)) = 𝐨 (𝐈 v) * 𝐨 (𝐈 w) := by
  simp only [outPC, (insPair_idLetters Cat ws X _).2, Section14Composite.leafPorts,
    List.map_append, PlusCatalogue.pws, List.flatMap_append, wordPerm_append]

theorem insPair_out (hσ : ∀ a : Letter, T.σ (X.letterOf (dualLetter a)) = (T.σ (X.letterOf a))⁻¹)
    {Y : Word} (hY : Cat.Listed Y) (w : Word) (n : ℕ) :
    𝐨 (𝐈 w) = 𝐨 (𝐈 (w.take n ++ (Y ++ dualStr 𝐊 Y) ++ w.drop n)) := by
  rw [insPair_append, insPair_append, insPair_append, rotOut_D T X hσ hY, rotOut_id T X hY,
    inv_mul_cancel, one_mul, ← insPair_append, List.take_append_drop]

private theorem insPair_vars (w : Word) : (𝐈 w).varKinds = [] :=
  List.length_eq_zero_iff.mp (bandIds_zero Cat ws w)

private theorem insPair_top (hact : ∀ t, act t 1 = 1) (w : Word) (y : List (Fin d)) (l : H) :
    𝐭 (𝐈 w) y l = 1 :=
  topCL_occFree code act 𝐢 𝐨 hact _ (bandIds_free Cat ws w) y l

end

private theorem insPair_comp {r s : CExpr P.R.signature} (hf : 𝐡 f g)
    (ho : 𝐨 r = 𝐨 s) (hv : r.varKinds = s.varKinds)
    (ht : ∀ y l, 𝐭 r y l = 𝐭 s y l) : 𝐡 (.comp f r) (.comp g s) where
  input := hf.input
  output := ho
  vars := by rw [CExpr.varKinds, CExpr.varKinds, hf.vars, hv]
  top y l := by
    have hn : nVars r = nVars s := congrArg List.length hv
    have hs (m n : ℕ) : (y.take (m+n)).take m = y.take m := by
      rw [List.take_take, min_eq_left (by omega)]
    simp only [topCL, EvenProg.nVars_comp, hs]
    rw [hf.top, hf.nv, hn, ht, hf.output, ho]
  src l vb y j hj := hf.src l vb y j hj

theorem InsAgree.pair (hf : 𝐡 f g) (hact : ∀ t, act t 1 = 1) {L L' R R' : Word}
    (hL : 𝐨 (𝐈 L) = 𝐨 (𝐈 L')) (hR : 𝐨 (𝐈 R) = 𝐨 (𝐈 R'))
    (pp : CExpr P.R.signature) :
    𝐡 (.comp f (.tensor (𝐈 L) (.tensor pp (𝐈 R))))
      (.comp g (.tensor (𝐈 L') (.tensor pp (𝐈 R')))) := by
  apply insPair_comp hf
  · simp only [outPC_tensor, hL, hR]
  · simp only [CExpr.varKinds, insPair_vars]
  · intro y l
    simp only [topCL, bandIds_zero, insPair_top Cat ws T (code := code) X hact,
      insPair_io, outPC_tensor, hL, hR]

theorem InsAgree.pairLeft (hf : 𝐡 f g) (hact : ∀ t, act t 1 = 1)
    (hσ : ∀ a : Letter, T.σ (X.letterOf (dualLetter a)) = (T.σ (X.letterOf a))⁻¹)
    {Y : Word} (hY : Cat.Listed Y) (L R : Word) (pp : CExpr P.R.signature) (n : ℕ) :
    𝐡 (.comp f (.tensor (𝐈 L) (.tensor pp (𝐈 R))))
      (.comp g (.tensor (𝐈 (L.take n ++ (Y ++ dualStr 𝐊 Y) ++ L.drop n)) (.tensor pp (𝐈 R)))) :=
  hf.pair hact (insPair_out Cat ws T X hσ hY L n) rfl pp

theorem InsAgree.pairRight (hf : 𝐡 f g) (hact : ∀ t, act t 1 = 1)
    (hσ : ∀ a : Letter, T.σ (X.letterOf (dualLetter a)) = (T.σ (X.letterOf a))⁻¹)
    {Y : Word} (hY : Cat.Listed Y) (L R : Word) (pp : CExpr P.R.signature) (n : ℕ) :
    𝐡 (.comp f (.tensor (𝐈 L) (.tensor pp (𝐈 R))))
      (.comp g (.tensor (𝐈 L) (.tensor pp (𝐈 (R.take n ++ (Y ++ dualStr 𝐊 Y) ++ R.drop n))))) :=
  hf.pair hact rfl (insPair_out Cat ws T X hσ hY R n) pp

variable {Δ Δ' : Disc Letter (Section14Composite.Piece P)}

theorem InsAgree.discPairLeft (hf : 𝐡 (𝐅 Δ) (𝐅 Δ')) (hact : ∀ t, act t 1 = 1)
    (hσ : ∀ a : Letter, T.σ (X.letterOf (dualLetter a)) = (T.σ (X.letterOf a))⁻¹)
    {Y : Word} (hY : Cat.Listed Y) (L V R : Word) (pp : Section14Composite.Piece P) (n : ℕ) :
    𝐡 (𝐅 (.pairing Δ L V R pp))
      (𝐅 (.pairing Δ' (L.take n ++ (Y ++ dualStr 𝐊 Y) ++ L.drop n) V R pp)) :=
  hf.pairLeft hact hσ hY L R pp.expr n

theorem InsAgree.discPairRight (hf : 𝐡 (𝐅 Δ) (𝐅 Δ')) (hact : ∀ t, act t 1 = 1)
    (hσ : ∀ a : Letter, T.σ (X.letterOf (dualLetter a)) = (T.σ (X.letterOf a))⁻¹)
    {Y : Word} (hY : Cat.Listed Y) (L V R : Word) (pp : Section14Composite.Piece P) (n : ℕ) :
    𝐡 (𝐅 (.pairing Δ L V R pp))
      (𝐅 (.pairing Δ' L V (R.take n ++ (Y ++ dualStr 𝐊 Y) ++ R.drop n) pp)) :=
  hf.pairRight hact hσ hY L R pp.expr n


end SymPlGH.Paper.Section14Record
