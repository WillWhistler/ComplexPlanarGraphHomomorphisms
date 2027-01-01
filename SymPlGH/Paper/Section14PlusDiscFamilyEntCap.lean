module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntId
public import SymPlGH.Paper.Section14PlusDiscFamilyRotWrapOut
public import SymPlGH.Paper.Section14PlusDiscFamilyCapBounds
public import SymPlGH.Paper.Section14RecordPlusEntryValuesSorts
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapCupPosIds

/-! # Reading the sort of a leaf in a grouped cap -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
    {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐈" => Cat.idPorts ws
local notation "𝐂" => Cat.capPorts ws
local notation "𝐎" => outPC T P.X 𝐖
local notation "𝐍" => inPC T P.X 𝐖
local notation "𝐋" => inLettersC P.X 𝐖
local notation "𝐄" => LeafEntry T 𝐍 𝐎 P.X 𝐖

private def CapEntryAtSrc (T : LiftedLetters RT P.R.letters H) (c : CExpr P.R.signature) : Prop :=
  ∀ (l : H) (o : ℕ) (x : ℕ × ℕ) (a : Fin RT.letters), 𝐄 l c o x a →
    ∃ j : ℕ, ((runSrc 𝐖 c o)[j]?).map Prod.fst = some x ∧
      (T.word (𝐋 c) (permLift (𝐍 c) l))[j]? = some a

private theorem capEntryAtSrc_id (ps : List (ℕ × Bool)) : CapEntryAtSrc Cat ws T (𝐈 ps) := by
  intro l o x a h
  obtain ⟨j, hx, ha⟩ := idPorts_entry Cat ws h
  rw [← rotPos_ends] at hx
  refine ⟨j, hx, ?_⟩
  rw [inPC, (rot_idPorts_letters Cat ws ps).1, permLift_wordPerm]
  exact ha

private theorem capEntryAtSrc_cap (p : ℕ × Bool) : CapEntryAtSrc Cat ws T (.cap p) := by
  rintro l o x a ⟨e, he, j, hj⟩
  simp only [leafInfo, List.mem_singleton] at he
  subst e
  rcases hj with hj | ⟨hx,-⟩
  · exact ⟨j, hj⟩
  · simp [runTgt] at hx

private theorem capEntryAtSrc_tensor {f g : CExpr P.R.signature}
    (hf : CapEntryAtSrc Cat ws T f) (hg : CapEntryAtSrc Cat ws T g) (hio : 𝐍 g = 𝐎 g) :
    CapEntryAtSrc Cat ws T (.tensor f g) := by
  rintro l o x a ⟨e, he, k, hk⟩
  rw [leafInfo, List.mem_append] at he
  have hrl := length_runSrc_inL (X := P.X) (ws := 𝐖) f o
  simp only [runSrc, inPC, inLettersC, wordPerm_append, T.word_append]
  rcases he with he | he
  · obtain ⟨j, hx, ha⟩ := hf _ _ x a ⟨e, he, k, hk⟩
    have hj := (List.getElem?_eq_some_iff.mp ha).1
    rw [LiftedLetters.length_word] at hj
    refine ⟨j, ?_, ?_⟩
    · rw [List.getElem?_append_left (by omega)]
      exact hx
    · rw [List.getElem?_append_left (by rw [LiftedLetters.length_word]; exact hj)]
      rw [← hio] at ha
      simpa only [inPC, permLift, mul_inv_rev, mul_assoc] using ha
  · obtain ⟨j, hx, ha⟩ := hg _ _ x a ⟨e, he, k, hk⟩
    refine ⟨(𝐋 f).length + j, ?_, ?_⟩
    · rw [List.getElem?_append_right (by omega), hrl, Nat.add_sub_cancel_left]
      exact hx
    · rw [List.getElem?_append_right (by rw [LiftedLetters.length_word]; omega),
        LiftedLetters.length_word, Nat.add_sub_cancel_left]
      simpa only [inPC, permLift, mul_inv_rev, mul_assoc, mul_inv_cancel_left] using ha

private theorem capEntry_letters (ps : List (ℕ × Bool)) :
    𝐋 (𝐂 ps) = (WordNode.dualWord (Cat.pws ws ps) ++ Cat.pws ws ps).map P.X.letterOf := by
  rcases ps with _|⟨p,_|⟨q,qs⟩⟩
  · rw [PlusCatalogue.capPorts, inLettersC, word_emptyPort]
    rfl
  · simp only [PlusCatalogue.capPorts, inLettersC, PlusCatalogue.pws, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
  · rw [PlusCatalogue.capPorts]
    case x_1 => simp
    simp only [inLettersC, (rot_idPorts_letters Cat ws _).1, pws_dualPorts, pws_cons,
      WordNode.dualWord_append, List.map_append, List.append_assoc]

variable (hσ : ∀ x, T.σ (P.X.letterOf (dualLetter x)) = (T.σ (P.X.letterOf x))⁻¹)
    (hdualL : ∀ (l : H) (x : Letter),
      T.lo (T.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (T.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)

include hσ hdualL hds

private theorem capEntry_of_src {ps : List (ℕ × Bool)} {l : H} {o k : ℕ}
    {x : ℕ × ℕ} {a : Fin RT.letters}
    (hk : ((runSrc 𝐖 (𝐂 ps) o)[k]?).map Prod.fst = some x)
    (ha : (T.word (𝐋 (𝐂 ps)) (permLift (𝐍 (𝐂 ps)) l))[k]? = some a) :
    ∃ j b, capGroupIndex (portLens 𝐖 ps) o x = some j ∧
      (T.word ((Cat.pws ws ps).map P.X.letterOf)
        (leftLift T.σ ((Cat.pws ws ps).map P.X.letterOf) l))[j]? = some b ∧
      RT.letterSort b = RT.letterSort a := by
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hk
  obtain ⟨j,hj,he,hcases⟩ := capGroup_src Cat ws ps o k v hv
  let w := Cat.pws ws ps
  have hl : (portLens 𝐖 ps).sum = w.length := by
    simp [portLens, w, PlusCatalogue.pws, List.length_flatMap]
  rw [hl] at hcases hj
  have hi : 𝐍 (𝐂 ps) = 1 := by
    rw [inPC, capEntry_letters, List.map_append, wordPerm_append, rotOut_dual T P.X hσ, mul_inv_cancel]
  rw [hi, permLift, inv_one, one_mul, capEntry_letters] at ha
  have hj' : j < (T.word (w.map P.X.letterOf) (leftLift T.σ (w.map P.X.letterOf) l)).length := by
    rwa [T.length_word, List.length_map]
  let b := (T.word (w.map P.X.letterOf) (leftLift T.σ (w.map P.X.letterOf) l))[j]
  have hb := List.getElem?_eq_getElem hj'
  have hb' : (T.word ((WordNode.dualWord w ++ w).map P.X.letterOf) l)[w.length+j]? = some b := by
    rw [List.map_append, T.word_append, List.getElem?_append_right
      (by rw [T.length_word, List.length_map, length_dualWord]; omega),
      T.length_word, List.length_map, length_dualWord, Nat.add_sub_cancel_left, rotOut_dual T P.X hσ]
    exact hb
  refine ⟨j, b, he, hb, ?_⟩
  rcases hcases with rfl|rfl
  · have hd := word_cap_dual (T := T) (X := P.X) (fun x => by rw [hσ, inv_mul_cancel]) hdualL w l hj hb'
    rw [← some_inj_of hd ha, hds]
  · rw [some_inj_of hb' ha]

/-- The grouped cap assigns each of its leaf letters to an input word position of the same sort. -/
theorem capPorts_entry {ps : List (ℕ × Bool)} {l : H} {o : ℕ} {x : ℕ × ℕ} {a : Fin RT.letters}
    (h : 𝐄 l (𝐂 ps) o x a) :
    ∃ j b, capGroupIndex (portLens 𝐖 ps) o x = some j ∧
      (T.word ((Cat.pws ws ps).map P.X.letterOf)
        (leftLift T.σ ((Cat.pws ws ps).map P.X.letterOf) l))[j]? = some b ∧
      RT.letterSort b = RT.letterSort a := by
  induction ps generalizing o with
  | nil =>
    obtain ⟨k, hk, ha⟩ := capEntryAtSrc_id Cat ws [] l o x a h
    exact capEntry_of_src Cat ws hσ hdualL hds hk ha
  | cons p ps ih =>
    cases ps with
    | nil =>
      obtain ⟨k, hk, ha⟩ := capEntryAtSrc_cap Cat ws p l o x a h
      exact capEntry_of_src Cat ws hσ hdualL hds hk ha
    | cons q qs =>
      have hid := rotArm_idPorts_eq Cat ws T (q::qs)
      have hc : 𝐍 (.cap p) = 𝐎 (.cap p) := by
        rw [inPC, outPC, inLettersC, outLettersC, List.map_append, wordPerm_append,
          rotOut_dual T P.X hσ, mul_inv_cancel]
        rfl
      have hio : 𝐍 (.tensor (.cap p) (𝐈 (q::qs))) = 𝐎 (.tensor (.cap p) (𝐈 (q::qs))) := by
        simp only [inPC, outPC, inLettersC, outLettersC, wordPerm_append] at hid hc ⊢
        rw [hid, hc]
      obtain ⟨e, he, k, hk⟩ := h
      rw [PlusCatalogue.capPorts] at he
      case x_1 => simp
      rw [leafInfo, List.mem_append] at he
      rcases he with he | he
      · have hf := capEntryAtSrc_tensor Cat ws (capEntryAtSrc_id Cat ws (dualPorts (q::qs)))
          (capEntryAtSrc_tensor Cat ws (capEntryAtSrc_cap Cat ws p)
            (capEntryAtSrc_id Cat ws (q::qs)) hid) hio
        obtain ⟨j, hx, ha⟩ := hf l o x a ⟨e, he, k, hk⟩
        exact capEntry_of_src Cat ws hσ hdualL hds hx ha
      · have hd : leafCount (𝐈 (dualPorts (q::qs))) = (portLens 𝐖 (q::qs)).length := by
          rw [capGroup_idcount Cat ws _ (by simp [dualPorts])]
          simp [dualPorts, portLens]
        have hr : leafCount (𝐈 (q::qs)) = (portLens 𝐖 (q::qs)).length := by
          rw [capGroup_idcount Cat ws _ (by simp)]
          simp [portLens]
        simp only [leafCount, hd, hr, ← Nat.add_assoc] at he
        obtain ⟨j, b, hj, hb, hs⟩ := ih ⟨e, he, k, hk⟩
        let n := (portWordAt 𝐖 p).length
        let m := (portWordAt 𝐖 q).length
        let ns := portLens 𝐖 qs
        refine ⟨n + j, b, ?_, ?_, hs⟩
        · have hlo := (capGroupIndex_bounds Cat ws hj).1
          exact (capGroup_inner n m ns o x hlo).trans (congrArg (Option.map (n + ·)) hj)
        · unfold n
          rw [pws_cons, List.map_append, T.word_append, List.getElem?_append_right
            (by rw [T.length_word, List.length_map]; omega), T.length_word, List.length_map,
            Nat.add_sub_cancel_left]
          simpa only [leftLift, wordPerm_append, mul_inv_rev, mul_assoc, mul_inv_cancel_left] using hb


end SymPlGH.Paper.Section14Record
