module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsCutRootSecs
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsCutBlock
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsShift
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The output `A` of a collected block at the cut

See Lemma 17.27.

The port laws of a collected block pair its output `A`, after the lines of its word, with its input `A`: the left
generators commute through the block with the sign `(-1)^u` of the line bit `u`, the right ones with no scalar. On the
letter `A` the sign is carried by the right generator, so on every nonzero bit block the sector at the output is the
sector at the input plus `u` (`sec_out_of_pair_laws`). Every coordinate of the words of a block is live, the sector of
the typed `X` vanishes on `A`, and the input `A` is read by the projector of the first tag of the configuration at the
outer label (`block_portA`). So the output `A` of every nonzero entry of the family at a collected block has a tag
whose sector at its labels is that of the first tag at the label plus the line bit
(`CutGaugeQ.aSec_of_block_laws`), the premise `BlockSecs` (`CutGaugeQ.blockSecs_of_laws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Pair

variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ} {K : KronCoords n J} (C : QCoordsK K)
  (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (rS : Fin n → Bool)

/-- `i` to a line exponent is the sign. -/
theorem iPow_qLineExp (u : Fin 2) : iPow (qLineExp u) = sgnOf u := by
  fin_cases u <;> simp [iPow, qLineExp, f4, sgnOf]

/-- The sign map on `Fin 2` is injective. -/
alias sgnOf_injective := SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp.sgnOf_inj

/-- **The pair laws of a line bit balance the sectors**: when the left generators at an output and an input position
commute through a matrix with the sign `(-1)^u` and the right ones with no scalar, both positions carrying their sign
by the right generator, every nonzero bit block has at the output the sector at the input plus `u`. -/
theorem sec_out_of_pair_laws {wo wi : List (Fin n)} (m m' : ℕ) (u : Fin 2)
    (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ) (ho : posRS rS wo m = true) (hi : posRS rS wi m' = true)
    (hK : ∀ r ∈ pairRels false false true true (qLineExp u) 0 false m m', KHolds C sec rS X r)
    (j : WordIdx C.dim₀ wo) (i : WordIdx C.dim₀ wi) (hne : bitBlk C.sp X j i ≠ 0) :
    posSec sec wo m j = posSec sec wi m' i + u := by
  have hb := sign_balance_of_pair_laws C sec rS m m' (qLineExp u) X (hK _ (by simp [pairRels]))
    (hK _ (by simp [pairRels])) j i hne
  rw [posDiag_qd, posDiag_qd, posDiag_qd, posDiag_qd, ho, hi, iPow_qLineExp] at hb
  simp only [qdAt, ↓reduceIte, Bool.false_eq_true, mul_one, one_mul] at hb
  have h2 : sgnOf (posSec sec wo m j + u) = sgnOf (posSec sec wi m' i) := by rw [sgnOf_add, hb]
  have h3 := sgnOf_injective h2
  have huu : u + u = 0 := by fin_cases u <;> rfl
  rw [← h3, add_assoc, huu, add_zero]

end Pair

/-- **The sector at the last position of a word** is that of its last letter. -/
theorem posSec_append_length {n : ℕ} {dim₀ : Fin n → ℕ} (sec : ∀ x, Fin (dim₀ x) → Fin 2) (xa : Fin n)
    (s : Fin 2) (hs : ∀ t, sec xa t = s) : ∀ (ws : List (Fin n)) (j : WordIdx dim₀ (ws ++ [xa])),
      posSec sec (ws ++ [xa]) ws.length j = s
  | [], j => hs j.1
  | _ :: ws, j => posSec_append_length sec xa s hs ws j.2

/-- The position sector of a one-letter index is the sector of its letter at that index. -/
theorem posSec_single {n : ℕ} {dim₀ : Fin n → ℕ} (sec : ∀ x, Fin (dim₀ x) → Fin 2) (x : Fin n)
    (j : WordIdx dim₀ [x]) : posSec sec [x] 0 j = sec x j.1 := rfl

/-- The first component of the bit split of a one-letter index is the bit split of its letter. -/
theorem splitW_single_fst {n : ℕ} {dim dim₀ μ : Fin n → ℕ} (sp : ∀ x, Fin (dim x) ≃ Fin (dim₀ x) × Fin (μ x))
    (x : Fin n) (i : WordIdx dim [x]) : (splitW sp [x] i).1.1 = (sp x i.1).1 := rfl

/-- The split side at the position just after `ws` in `ws ++ [xa]` is `rS xa`. -/
theorem posRS_append_length {n : ℕ} (rS : Fin n → Bool) (xa : Fin n) :
    ∀ ws : List (Fin n), posRS rS (ws ++ [xa]) ws.length = rS xa
  | [] => rfl
  | _ :: ws => posRS_append_length rS xa ws

/-- **Every coordinate tuple of a word whose letters have only images of the embedding is an image.** -/
theorem exists_embW {n : ℕ} {d d' : Fin n → ℕ} (emb : ∀ x, Fin (d' x) → Fin (d x)) :
    ∀ (w : List (Fin n)), (∀ x ∈ w, ∀ t, ∃ t', emb x t' = t) → ∀ o : WordIdx d w, ∃ o', embW emb w o' = o
  | [], _, _ => ⟨(), rfl⟩
  | x :: w, h, (t, o) => by
    obtain ⟨t', ht⟩ := h x List.mem_cons_self t
    obtain ⟨o', ho⟩ := exists_embW emb w (fun y hy => h y (List.mem_cons_of_mem _ hy)) o
    exact ⟨(t', o'), by simp [embW, ht, ho]⟩

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} {ρ : CompiledRoles T N W}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} {P : PlainPalette R line neutral evenSort reader} {σ' : Fin T.letters → ι}
  {LB : LetterBends ρ F σ'} {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {G' : Type} [Fintype G'] [DecidableEq G']
  {TA : G' → ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
    (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ}
  {ιg : G' → G'} {blkOf : G' → Blk × Blk} {K : ℕ}
  {PX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ}

open scoped Notation.LA_strands

variable {V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G'} {multA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin 2}
  {rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B}
  {blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk}
  {rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B}
  {multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K}
  {liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool}
  {πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l}
  {lA GrA : ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ} {Mq : QMultCoords K}

namespace CutGaugeQ

variable (hQ : CutGaugeQ ρ P σ' LB ML MR TA ιg blkOf PX V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA
    lX rX GrX Mq)
  (hlA2 : ∀ l m, lA l m * lA l m = 1) (hlX2 : ∀ b l m, lX b l m * lX b l m = PX b l m)

open scoped Notation.PG Notation.K₀_CQ

variable (ρ σ')

variable {D : ℕ} [NeZero D] {Gl : Type} [CommGroup Gl] [MulAction Gl J₀] (tagTr : Fin D → Gl) (tg : Fin D → G')
  (Pt : ∀ x : Fin T.letters, Fin D → Matrix (Fin (pdim PG (someL σ') x)) (Fin (pdim PG (someL σ') x)) ℂ)

open scoped Notation.SA

variable (hPtA : ∀ v (p : J₀ × J₀) (c : R.Idx (.letter LA) p.1 p.2),
    InSupp (Pt (ρ.letter .even) v) (totEquiv PG (someL σ') (ρ.letter .even) ⟨p, c⟩) → famA p.1 p.2 c = tg v)
  (hshift : ∀ x v s, IsSortT ρ x → InSupp (Pt x v) s →
    (coordLabels PG (someL σ') x s).2 = (tagSteps tagTr v : Equiv.Perm J₀) • (coordLabels PG (someL σ') x s).1)


variable (roleOf : Fin T.signature.coupons → CompiledRole N W) (hcoup : ∀ c, ρ.coupon (roleOf c) = c)
  (hinj : ∀ k, roleOf (ρ.coupon k) = k) (lineR : LineLetter N → Equiv.Perm J₀)
  (hL : LineDims ρ lineR PG (someL σ'))
  (Fam : List (Fin D) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix ((PG).Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      ((PG).Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
  (uC : Fin (withReaders T.signature).coupons → Config D → J₀ → J₀ → Fin 2 × Fin 2)

open scoped Notation.KF

set_option hygiene false in
local notation "UB" w:max z:max refs:max b:max c:max =>
  uC (Fin.castAdd T.letters (ρ.coupon (.block w))) (refConfig (z, z) refs) b c

variable (hσ : Function.Injective σ') (rS : Fin T.letters → Bool)

open Classical in
include hσ in
/-- **A live coordinate of a letter outside `X` is the embedding of a live coordinate.** -/
theorem exists_liveEmb (x : Fin T.letters) (hX : ¬ ∃ b, x = ρ.letter (.odd b)) (t : Fin (pdim PG (someL σ') x)) :
    ∃ t', liveEmb K₀ (hQ.LiveKG ρ σ') x t' = t := by
  obtain ⟨⟨p, c⟩, rfl⟩ := (totEquiv PG (someL σ') x).surjective t
  have hlive : hQ.LiveKG ρ σ' x (totEquiv PG (someL σ') x ⟨p, c⟩) := by
    rw [liveKG_tot]
    exact liveY_of_not_X hσ x hX _ _ _
  exact ⟨(liveEnum K₀ (hQ.LiveKG ρ σ') x).symm ⟨_, hlive⟩, by simp only [liveEmb, Equiv.apply_symm_apply]⟩

open Classical in
/-- **The output `A` after letters other than `A` has the sector prescribed** when the sector of the matrix part at
the last position is the prescribed one. -/
theorem wordIn₀_ASec_append (s : Fin 2) : ∀ (ws : List (Fin T.letters)), ρ.letter .even ∉ ws →
    ∀ o : WordIdx (liveCoords K₀ (hQ.LiveKG ρ σ')).dim (ws ++ [ρ.letter .even]),
      posSec (hQ.qSecA ρ σ' hlA2 hlX2 hσ) (ws ++ [ρ.letter .even]) ws.length
        (splitW (CQ).sp (ws ++ [ρ.letter .even]) o).1 = s →
      WordIn₀ (hQ.ASec ρ σ' (fun _ => s)) _ (embW (liveEmb K₀ (hQ.LiveKG ρ σ')) (ws ++ [ρ.letter .even]) o)
  | [], _, (t', ()), h => by
    refine ⟨?_, trivial⟩
    intro _ p c hu
    rw [← hQ.qSecA_sp hlA2 hlX2 hσ t' p c hu]
    exact h
  | x :: ws, hws, (t', o), h => by
    refine ⟨fun hx => absurd (hx ▸ List.mem_cons_self) hws, ?_⟩
    exact wordIn₀_ASec_append s ws (fun h' => hws (List.mem_cons_of_mem _ h')) o h

open Classical in
/-- **The output `A` of a nonzero entry of a matrix satisfying the pair laws of a line bit `u`** between the output `A`
after letters outside `A` and `X` and the input `A` at the summed sectors on the live coordinates has a tag of sector
`s + u` at its labels, when the input has a tag of sector `s`. -/
theorem aSec_of_block_laws (hrSA : rS (ρ.letter .even) = true) {wo wi : List (Fin T.letters)}
    (ws : List (Fin T.letters)) (hwo : wo = ws ++ [ρ.letter .even]) (hwi : wi = [ρ.letter .even])
    (hws : ∀ x ∈ ws, x ≠ ρ.letter .even ∧ ¬ ∃ b, x = ρ.letter (.odd b)) (m : ℕ) (hm : m = ws.length)
    (u s : Fin 2) (X : Matrix (WordIdx (pdim PG (someL σ')) wo) (WordIdx (pdim PG (someL σ')) wi) ℂ)
    (hK : ∀ r ∈ pairRels false false true true (qLineExp u) 0 false m 0,
      KHolds (CQ) (fun x t => hQ.qSecQ ρ σ' hlA2 hlX2 hσ x t + hQ.qSecA ρ σ' hlA2 hlX2 hσ x t) rS
        (fun j i => X (embW (liveEmb K₀ (hQ.LiveKG ρ σ')) wo j) (embW (liveEmb K₀ (hQ.LiveKG ρ σ')) wi i)) r)
    (o : WordIdx (pdim PG (someL σ')) wo) (i : WordIdx (pdim PG (someL σ')) wi)
    (hi : WordIn₀ (hQ.ASec ρ σ' (fun _ => s)) wi i) (hne : X o i ≠ 0) :
    WordIn₀ (hQ.ASec ρ σ' (fun _ => s + u)) wo o := by
  subst hwo hwi hm
  have hAX : ¬ ∃ b, ρ.letter .even = ρ.letter (.odd b) := fun ⟨b, hb⟩ => letter_odd_ne_even ρ b hb.symm
  obtain ⟨o', rfl⟩ := exists_embW (liveEmb K₀ (hQ.LiveKG ρ σ')) _ (fun x hx t => by
    rcases List.mem_append.mp hx with hx | hx
    · exact hQ.exists_liveEmb ρ σ' hσ x (hws x hx).2 t
    · obtain rfl := List.mem_singleton.mp hx
      exact hQ.exists_liveEmb ρ σ' hσ _ hAX t) o
  obtain ⟨i', rfl⟩ := exists_embW (liveEmb K₀ (hQ.LiveKG ρ σ')) _ (fun x hx t => by
    obtain rfl := List.mem_singleton.mp hx
    exact hQ.exists_liveEmb ρ σ' hσ _ hAX t) i
  have hbb : bitBlk (CQ).sp
      (fun j i => X (embW (liveEmb K₀ (hQ.LiveKG ρ σ')) (ws ++ [ρ.letter .even]) j)
        (embW (liveEmb K₀ (hQ.LiveKG ρ σ')) [ρ.letter .even] i))
      (splitW (CQ).sp (ws ++ [ρ.letter .even]) o').1 (splitW (CQ).sp [ρ.letter .even] i').1 ≠ 0 := by
    intro h0
    have e := congrFun (congrFun h0 (splitW (CQ).sp (ws ++ [ρ.letter .even]) o').2)
      (splitW (CQ).sp [ρ.letter .even] i').2
    simp only [bitBlk, Prod.mk.eta, Equiv.symm_apply_apply, Matrix.zero_apply] at e
    exact hne e
  have ho : posRS rS (ws ++ [ρ.letter .even]) ws.length = true := by rw [posRS_append_length]; exact hrSA
  have hi0 : posRS rS [ρ.letter .even] 0 = true := hrSA
  have hbal := sec_out_of_pair_laws (CQ)
    (fun x t => hQ.qSecQ ρ σ' hlA2 hlX2 hσ x t + hQ.qSecA ρ σ' hlA2 hlX2 hσ x t) rS ws.length 0 u
    (fun j i => X (embW (liveEmb K₀ (hQ.LiveKG ρ σ')) (ws ++ [ρ.letter .even]) j)
      (embW (liveEmb K₀ (hQ.LiveKG ρ σ')) [ρ.letter .even] i)) ho hi0 hK _ _ hbb
  have hQ0 : ∀ t, hQ.qSecQ ρ σ' hlA2 hlX2 hσ (ρ.letter .even) t = 0 := fun t =>
    hQ.qSecQ_eq_zero ρ σ' hlA2 hlX2 hσ _ t (fun ⟨b, hb⟩ => letter_odd_ne_even ρ b hb.symm)
  rw [posSec_add, posSec_append_length _ _ 0 hQ0, zero_add] at hbal
  have hin : posSec (fun x t => hQ.qSecQ ρ σ' hlA2 hlX2 hσ x t + hQ.qSecA ρ σ' hlA2 hlX2 hσ x t)
      [ρ.letter .even] 0 (splitW (CQ).sp [ρ.letter .even] i').1 = s := by
    rw [posSec_single, splitW_single_fst, hQ0, zero_add]
    obtain ⟨⟨pr, c⟩, hpc⟩ := (totEquiv PG (someL σ') (ρ.letter .even)).surjective
      (liveEnum K₀ (hQ.LiveKG ρ σ') (ρ.letter .even) i'.1).1
    rw [hQ.qSecA_sp hlA2 hlX2 hσ i'.1 pr c hpc.symm]
    exact hi.1 rfl pr c hpc.symm
  refine hQ.wordIn₀_ASec_append ρ σ' hlA2 hlX2 hσ (s + u) ws (fun h => (hws _ h).1 rfl) o' ?_
  rw [hbal, hin]

open Classical in
include hPtA hshift in
/-- **The premise on the collected blocks with the sector of the first tag at the label plus the line bit**, when the
port laws of the blocks hold at the summed sectors on the live coordinates of their families. -/
theorem blockSecs_of_laws (hinj : ∀ k, roleOf (ρ.coupon k) = k) (hrSA : rS (ρ.letter .even) = true)
    (hXT : ∀ (w : W) (z : List (Fin D)) (refs : TagRefs) (b c : J₀),
      ∀ r ∈ roleRels ρ (UB w z refs b c) (.block w),
        KHolds (CQ) (fun x t => hQ.qSecQ ρ σ' hlA2 hlX2 hσ x t + hQ.qSecA ρ σ' hlA2 hlX2 hσ x t) rS
          (fun j i => (KF z) (Fin.castAdd T.letters (ρ.coupon (.block w)), refs) b c
            (embW (liveEmb K₀ (hQ.LiveKG ρ σ')) _ j) (embW (liveEmb K₀ (hQ.LiveKG ρ σ')) _ i)) r) :
    hQ.BlockSecs ρ σ' Pt roleOf Fam
      (fun w τ b c => (SA) τ.1 b + (uC (Fin.castAdd T.letters (ρ.coupon (.block w))) τ b c).1) :=
  fun w z refs b c o i hne =>
    hQ.aSec_of_block_laws ρ σ' hlA2 hlX2 hσ rS hrSA _ (block_output ρ w) (block_input ρ w)
      (fun x hx => by
        obtain ⟨ℓ, -, rfl⟩ := List.mem_map.mp hx
        exact ⟨line_ne_even ρ ℓ, fun ⟨b, hb⟩ => by
          have := ρ.letter_injective hb
          cases ℓ
          simp [CompiledLetter.ofLine] at this⟩)
      _ (List.length_map _).symm _ _ _ (hXT w z refs b c) o i
      (hQ.wordIn₀_ASec_of_portA ρ σ' tagTr tg Pt hPtA hshift _ _ _ (fun _ => (SA) (refConfig (z, z) refs).1 b) i
        (fun _ => rfl) (block_portA ρ roleOf PG σ' Pt Fam hinj w z refs b c o i hne)) hne

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
