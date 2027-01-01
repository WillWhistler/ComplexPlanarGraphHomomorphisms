module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntIdMarks
public import SymPlGH.Paper.Section14PlusDiscFamilyEntTb

/-! # Typed marks of transport through a nonempty list of ports -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
    {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
    {α : Type} {R : α → Fin RT.letters → Prop}
    {pI : ℕ → ℕ → α} {sI : ℕ → α} {D : List (ℕ × Bool)} {q : ℕ × Bool}
    {o t M : ℕ} {l : H}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐯" w:arg => List.map P.X.letterOf w
local notation "𝐩" q:arg => portWordAt 𝐖 q
local notation "𝐩𝐞" ps:arg => wordPerm T.σ (𝐯 (Cat.pws ws ps))
local notation "𝐋" l:arg ps:arg => permLift (𝐩𝐞 ps) l
local notation "𝐦" => EntMarks Cat ws T R
local notation "𝐩𝐦" => EntPortMarks Cat ws T R pI
local notation "𝐬𝐦" => EntCurrMarks Cat ws T R sI

theorem entOut_transF (h : EntBankLaws Cat T) (hq : ∀ q ∈ D, q.1 < Cat.n1 ws)
    (hM : Cat.bank M) (hne : D ≠ []) :
    𝐨 (Cat.transF ws D M) = 𝐩𝐞 D := by
  cases D with
  | nil => contradiction
  | cons q D =>
    have hj := hq q (by simp)
    cases D with
    | nil =>
      simpa only [PlusCatalogue.transF, PlusCatalogue.pws, List.flatMap_cons,
        List.flatMap_nil, List.append_nil] using entOut_transB (q := q) h hj hM
    | cons b L =>
      change 𝐨 (.tensor (Cat.transB ws q (Cat.trF ws (b :: L) M)) (Cat.idPorts ws (b :: L))) = _
      rw [outPC_tensor, entOut_idPorts, entOut_transB h hj (h.trF (b :: L) hM)]
      simp only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_append, wordPerm_append]

private theorem entTf_B (h : EntBankLaws Cat T) (hq : q.1 < Cat.n1 ws)
    (hM : Cat.bank M) (hp : 𝐩𝐦 (q :: D) t l) (hs : 𝐬𝐦 (q :: D) M t l) :
    𝐦 (sideTbImg (𝐩 q).length pI sI t o) (Cat.transB ws q (Cat.trF ws D M)) o (𝐋 l D) := by
  apply entMarks_transB h hq (h.trF D hM) (hp [] q D rfl)
  · have h0 := hs 0 (Nat.zero_le _)
    rw [Nat.add_zero, List.drop_zero, PlusCatalogue.trF, pws_cons, List.map_append,
      permLift_wordPerm, leftLift_append] at h0
    simp only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact h0
  · exact hs 1 (by simp)

/-- The current and port images of the tail start one position later.
The first port occurs both as an identity and in its own transport. -/
theorem entMarks_transF (h : EntBankLaws Cat T) (hq : ∀ q ∈ D, q.1 < Cat.n1 ws)
    (hM : Cat.bank M) (hne : D ≠ []) (hp : 𝐩𝐦 D t l) (hs : 𝐬𝐦 D M t l) :
    𝐦 (sideTfImg Cat ws pI sI D t o) (Cat.transF ws D M) o l := by
  induction D generalizing o t with
  | nil => contradiction
  | cons q D ih =>
    have hj := hq q (by simp)
    cases D with
    | nil =>
      have hb := entTf_B (o := o) h hj hM hp hs
      change 𝐦 (sideTbImg (𝐩 q).length pI sI t o) (Cat.transB ws q M) o l
      simpa only [PlusCatalogue.trF, PlusCatalogue.pws, List.flatMap_nil, List.map_nil, wordPerm_nil,
        permLift, inv_one, one_mul] using hb
    | cons b L =>
      have hq' : ∀ u ∈ b :: L, u.1 < Cat.n1 ws :=
        fun u hu => hq u (List.mem_cons_of_mem _ hu)
      have hp' : 𝐩𝐦 (b :: L) (t+1) l := by
        intro pre p suf he j a ha
        have h0 := hp (q :: pre) p suf (by rw [he]; rfl) j a ha
        simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using h0
      have hs' : 𝐬𝐦 (b :: L) M (t+1) l := by
        intro m hm
        have h0 := hs (m+1) (Nat.succ_le_succ hm)
        simpa only [List.drop_succ_cons, Nat.add_assoc, Nat.add_comm 1] using h0
      have hu : o + leafCount (CExpr.tensor (.identity q) (Cat.transF ws (b :: L) M) : CExpr P.R.signature) =
          o + 1 + sideTfLeaves (b :: L) := by
        simp only [leafCount, leafCount_transF, Nat.add_assoc]
      have hv : leafCount (Cat.transB ws q (Cat.trF ws (b :: L) M)) = 3 := rfl
      change 𝐦 _ (.comp (.tensor (.identity q) (Cat.transF ws (b :: L) M))
        (.tensor (Cat.transB ws q (Cat.trF ws (b :: L) M)) (Cat.idPorts ws (b :: L)))) o l
      apply EntMarks.comp
      · apply EntMarks.tensor
        · rw [entOut_transF h hq' hM (by simp)]
          refine (entMarks_identity (t := t) (pI := pI) (hp [] q (b :: L) rfl)).congr ?_
          intro x hx hy
          simp only [leafCount] at hy
          simp only [sideTfImg, ite_eq_left (show x.1 = o by omega)]
        · refine (ih (o := o+1) hq' (by simp) hp' hs').congr ?_
          intro x hx hy
          rw [leafCount_transF] at hy
          simp only [sideTfImg, ite_eq_right (show x.1 ≠ o by omega), ite_eq_left hy]
      · rw [hu]
        apply EntMarks.tensor
        · rw [entOut_idPorts]
          refine (entTf_B h hj hM hp hs).congr ?_
          intro x hx hy
          rw [hv] at hy
          rw [sideTfImg, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        · rw [hv, show o + 1 + sideTfLeaves (b :: L) + 3 = o + 4 + sideTfLeaves (b :: L) by omega]
          refine (entMarks_idPorts hp').congr ?_
          intro x hx _
          rw [sideTfImg, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]


end SymPlGH.Paper.Section14Record
