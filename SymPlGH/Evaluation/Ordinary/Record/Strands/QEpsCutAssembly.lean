module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsCutRoles
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitGaugeMult
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The sector vectors of the configured family at the cut

See Lemmas 17.26 and 17.27 (the twist of a corner of `A`; the tags and labels, hence the twists of the legs of `A`,
are fixed before the bits are summed). The record is decided by: root and counit at the unit, the guarded roles
through their ports, the readers by their tags, the collected blocks by the reference they carry.

At the cut the projector of a tag of `A` holds the coordinates of the tag (`hPtA`) and steps the labels by the
transition of the tag (`hshift`), so the sector of a read leg of `A` is the sector `gaugeSgA` of the tag at its first
label and its step (`CutGaugeQ.wordIn₀_ASec_of_portA`). With the read legs of the roles (`copy_portA`, …) the sectors
of the legs of `A` of every nonzero entry of the configured family are read off the configuration of its atom and its
outer labels (`roleSo`, `roleSi`, `soCut`, `siCut`; `CutGaugeQ.cfg_ASec`): the legs of `A` that no projector reads,
the output of the root, the two legs of a reader of `A` and the output `A` of a collected block, carry the sectors
their families carry (`hRoot`, `hRead`, `hBlock`). So the sector vectors of the nonzero bit blocks of the configured
family on the live coordinates are those read off the configurations (`CutGaugeQ.epsOfA_cfg_eq_εCut`, the
hypothesis `hεC` with `εC := εCut ρ (soCut …) (siCut …)`).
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


section Sectors

variable {N' : ℕ} {W' : Type} {T' : TypedRecordTables Lp} {D : ℕ} {J : Type}
  (sa : Fin D → J → Fin 2) (step : Fin D → J → J) (lineR : LineLetter N' → Equiv.Perm J)
  (rootSec readSec : Config D → J → J → Fin 2) (blkSec : W' → Config D → J → J → Fin 2)

/-- **The sectors of the output legs of `A` of a role** read off its configuration and its outer labels: at the
ports read by the tags, the sector `sa` of the tag at the first label of the port; at the root and at the output of
a collected block the sectors `rootSec`, `blkSec` their families carry. -/
def roleSo : CompiledRole N' W' → Config D → J → J → ℕ → Fin 2
  | .copy, τ, b, _ => fun m => if m = 0 then sa τ.2.1 b else sa τ.2.2 (step τ.2.1 b)
  | .split _, τ, b, _ => fun _ => sa τ.2.2 (step τ.2.1 b)
  | .evenField _, τ, b, _ => fun _ => sa τ.2.1 b
  | .root, τ, b, c => fun _ => rootSec τ b c
  | .block w, τ, b, c => fun _ => blkSec w τ b c
  | _, _, _, _ => fun _ => 0

/-- **The sectors of the input legs of `A` of a role** read off its configuration and its outer label: at the ports
read by the first tag, the sector `sa` of the tag at the first label of the port. -/
def roleSi : CompiledRole N' W' → Config D → J → J → ℕ → Fin 2
  | .copy, τ, b, _ => fun _ => sa τ.1 b
  | .cup _, τ, b, _ => fun _ => sa τ.1 b
  | .counit, τ, b, _ => fun _ => sa τ.1 b
  | .block _, τ, b, _ => fun _ => sa τ.1 b
  | .evenField r, τ, b, _ => fun _ => sa τ.1 (lineR (r, false) • b)
  | .oddField r o, τ, b, _ => fun _ => sa τ.1 (lineR (r, !o) • b)
  | _, _, _, _ => fun _ => 0

variable (roleOf : Fin T'.signature.coupons → CompiledRole N' W')

/-- **The sectors of the output legs of `A` of an atom**: those of its role at a coupon, `readSec` at a reader. -/
def soCut : Fin (withReaders T'.signature).coupons → Config D → J → J → ℕ → Fin 2 := fun k =>
  Fin.addCases (motive := fun _ => Config D → J → J → ℕ → Fin 2) (fun c => roleSo sa step rootSec blkSec (roleOf c))
    (fun _ τ b c _ => readSec τ b c) k

/-- **The sectors of the input legs of `A` of an atom**: those of its role at a coupon, `readSec` at a reader. -/
def siCut : Fin (withReaders T'.signature).coupons → Config D → J → J → ℕ → Fin 2 := fun k =>
  Fin.addCases (motive := fun _ => Config D → J → J → ℕ → Fin 2) (fun c => roleSi sa lineR (roleOf c))
    (fun _ τ b c _ => readSec τ b c) k

end Sectors

/-- **A word without a letter lies in sets of matrix parts that are free off the letter.** -/
theorem wordIn₀_of_not_mem {n : ℕ} {dim₀ : Fin n → ℕ} (xa : Fin n) :
    ∀ (w : List (Fin n)) (Q : ℕ → ∀ x : Fin n, Fin (dim₀ x) → Prop) (o : WordIdx dim₀ w),
      (∀ m x s, x ≠ xa → Q m x s) → xa ∉ w → WordIn₀ Q w o
  | [], _, _, _, _ => trivial
  | x :: w, Q, (t, o), hQ, hw => by
    refine ⟨hQ 0 x t fun h => hw (h ▸ List.mem_cons_self), ?_⟩
    exact wordIn₀_of_not_mem xa w (fun m => Q (m + 1)) o (fun m x s hx => hQ (m + 1) x s hx)
      fun h => hw (List.mem_cons_of_mem _ h)

/-- The letter `A` is not in the image of a word without `A`. -/
theorem even_not_mem_map (ws : List (CompiledLetter N)) (h : CompiledLetter.even ∉ ws) :
    ρ.letter .even ∉ ws.map ρ.letter := by
  simp only [List.mem_map, not_exists, not_and]
  intro y hy he
  exact h (ρ.letter_injective he ▸ hy)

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

include hPtA hshift in
/-- **A read leg of `A` at the cut has the sector of its tag at its first label and its step**: the sets of the read
legs of `A` lie in the sets prescribing these sectors. -/
theorem wordIn₀_ASec_of_portA : ∀ (w : List (Fin T.letters)) (vs : ℕ → Fin D) (ls : ℕ → J₀) (s : ℕ → Fin 2)
    (o : WordIdx (pdim PG (someL σ')) w), (∀ m, s m = (SA) (vs m) (ls m)) →
    WordIn (PortA ρ PG σ' Pt vs ls) w o → WordIn₀ (hQ.ASec ρ σ' s) w o
  | [], _, _, _, _, _, _ => trivial
  | x :: w, vs, ls, s, (t, o), hs, ⟨h0, h⟩ => by
    refine ⟨?_, wordIn₀_ASec_of_portA w (fun m => vs (m + 1)) (fun m => ls (m + 1)) (fun m => s (m + 1)) o
      (fun m => hs (m + 1)) h⟩
    intro hx
    subst hx
    rintro ⟨l, m⟩ c rfl
    obtain ⟨hin, hl⟩ := h0 rfl
    have hf := hPtA _ (l, m) c hin
    have hst := hshift _ _ _ (isSortT_even ρ) hin
    rw [coordLabels_totEquiv] at hl hst
    simp only at hl hst hf
    rw [hs 0, hf, hst, hl]

variable (roleOf : Fin T.signature.coupons → CompiledRole N W) (hcoup : ∀ c, ρ.coupon (roleOf c) = c)
  (hinj : ∀ k, roleOf (ρ.coupon k) = k) (lineR : LineLetter N → Equiv.Perm J₀)
  (hL : LineDims ρ lineR PG (someL σ'))
  (Fam : List (Fin D) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix ((PG).Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      ((PG).Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
  (rootSec readSec : Config D → J₀ → J₀ → Fin 2) (blkSec : W → Config D → J₀ → J₀ → Fin 2)

open scoped Notation.KF

set_option hygiene false in
local notation "SO" => soCut (SA) (fun (v : Fin D) (l : J₀) => (tagSteps tagTr v : Equiv.Perm J₀) • l) rootSec
  readSec blkSec roleOf

set_option hygiene false in
local notation "SI" => siCut (SA) lineR readSec roleOf

/-- **The premise on the root**: the output `A` of a nonzero entry of the configured family at the root has the
sector `rootSec` of its configuration and outer labels. -/
def RootSecs : Prop :=
  ∀ (z : List (Fin D)) (refs : TagRefs) (b c : J₀)
    (o : WordIdx (pdim PG (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .root))))
    (i : WordIdx (pdim PG (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .root)))),
    (KF z) (Fin.castAdd T.letters (ρ.coupon .root), refs) b c o i ≠ 0 →
      WordIn₀ (hQ.ASec ρ σ' (fun _ => rootSec (refConfig (z, z) refs) b c)) _ o

/-- **The premise on the collected blocks**: the output `A` of a nonzero entry of the configured family at a collected
block has the sector `blkSec` of its word, its configuration and its outer labels. -/
def BlockSecs : Prop :=
  ∀ (w : W) (z : List (Fin D)) (refs : TagRefs) (b c : J₀)
    (o : WordIdx (pdim PG (someL σ'))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (i : WordIdx (pdim PG (someL σ'))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w))))),
    (KF z) (Fin.castAdd T.letters (ρ.coupon (.block w)), refs) b c o i ≠ 0 →
      WordIn₀ (hQ.ASec ρ σ' (fun _ => blkSec w (refConfig (z, z) refs) b c)) _ o

/-- **The premise on the readers of `A`**: both legs of a nonzero entry of the configured family at a reader of `A`
have the sector `readSec` of its configuration and outer labels. -/
def ReadSecs : Prop :=
  ∀ (z : List (Fin D)) (refs : TagRefs) (b c : J₀)
    (o : WordIdx (pdim PG (someL σ'))
      ((withReaders T.signature).output (Fin.natAdd T.signature.coupons (ρ.letter .even))))
    (i : WordIdx (pdim PG (someL σ'))
      ((withReaders T.signature).input (Fin.natAdd T.signature.coupons (ρ.letter .even)))),
    (KF z) (Fin.natAdd T.signature.coupons (ρ.letter .even), refs) b c o i ≠ 0 →
      WordIn₀ (hQ.ASec ρ σ' (fun _ => readSec (refConfig (z, z) refs) b c)) _ o ∧
        WordIn₀ (hQ.ASec ρ σ' (fun _ => readSec (refConfig (z, z) refs) b c)) _ i

/-- A word without `A` lies in the sets prescribing sectors of `A`. -/
theorem wordIn₀_ASec_of_not_mem (s : ℕ → Fin 2) (w : List (Fin T.letters)) (o : WordIdx (pdim PG (someL σ')) w)
    (hw : ρ.letter .even ∉ w) : WordIn₀ (hQ.ASec ρ σ' s) w o :=
  wordIn₀_of_not_mem (ρ.letter .even) w _ o (fun _ _ _ hx h => absurd h hx) hw

include hPtA hshift hcoup hinj hL in
/-- **The sectors of the legs of `A` of the nonzero entries of the configured family at the cut are read off the
configurations and the outer labels** (`soCut`, `siCut`), given the sectors carried by the root (`hRoot`), the
collected blocks (`hBlock`) and the readers of `A` (`hRead`). -/
theorem cfg_ASec (hRoot : hQ.RootSecs ρ σ' Pt roleOf Fam rootSec)
    (hBlock : hQ.BlockSecs ρ σ' Pt roleOf Fam blkSec) (hRead : hQ.ReadSecs ρ σ' Pt roleOf Fam readSec)
    (z : List (Fin D)) (a : RefAtom (withReaders T.signature)) (b c : J₀)
    (o : WordIdx (pdim PG (someL σ')) ((withReaders T.signature).output a.1))
    (i : WordIdx (pdim PG (someL σ')) ((withReaders T.signature).input a.1)) (hne : (KF z) a b c o i ≠ 0) :
    WordIn₀ (hQ.ASec ρ σ' ((SO) a.1 (refConfig (z, z) a.2) b c)) _ o ∧
      WordIn₀ (hQ.ASec ρ σ' ((SI) a.1 (refConfig (z, z) a.2) b c)) _ i := by
  obtain ⟨a₁, r⟩ := a
  induction a₁ using Fin.addCases with
  | left cc =>
    obtain ⟨k, rfl⟩ : ∃ k, cc = ρ.coupon k := ⟨roleOf cc, (hcoup cc).symm⟩
    simp only [soCut, siCut, Fin.addCases_left, hinj]
    have conv := hQ.wordIn₀_ASec_of_portA ρ σ' tagTr tg Pt hPtA hshift
    have nm := fun (s : ℕ → Fin 2) (ws : List (CompiledLetter N)) (h : CompiledLetter.even ∉ ws) w
      (hw : w = ws.map ρ.letter) (o : WordIdx (pdim PG (someL σ')) w) =>
      hQ.wordIn₀_ASec_of_not_mem ρ σ' s w o (hw ▸ even_not_mem_map (ρ := ρ) ws h)
    cases k with
    | copy =>
      obtain ⟨h1, h2⟩ := copy_portA ρ roleOf tagTr PG σ' Pt Fam hinj hshift z r b c o i hne
      exact ⟨conv _ _ _ _ o (fun m => by by_cases hm : m = 0 <;> simp [roleSo, hm]) h1,
        conv _ _ _ _ i (fun _ => rfl) h2⟩
    | split ob =>
      obtain ⟨h1, -⟩ := split_portA ρ roleOf tagTr PG σ' Pt Fam hinj hshift ob z r b c o i hne
      exact ⟨conv _ _ _ _ o (fun _ => rfl) h1, nm _ _ (by simp [CompiledRole.input]) _ (coupon_in_eq ρ _) i⟩
    | cup ob =>
      obtain ⟨-, h2⟩ := cup_portA ρ roleOf PG σ' Pt Fam hinj ob z r b c o i hne
      exact ⟨nm _ _ (by simp [CompiledRole.output]) _ (coupon_out_eq ρ _) o, conv _ _ _ _ i (fun _ => rfl) h2⟩
    | counit =>
      have h2 := counit_portA ρ roleOf PG σ' Pt Fam hinj z r b c o i hne
      exact ⟨nm _ _ (by simp [CompiledRole.output]) _ (coupon_out_eq ρ _) o, conv _ _ _ _ i (fun _ => rfl) h2⟩
    | root =>
      exact ⟨hRoot z r b c o i hne, nm _ _ (by simp [CompiledRole.input]) _ (coupon_in_eq ρ _) i⟩
    | block w =>
      exact ⟨hBlock w z r b c o i hne,
        conv _ _ _ _ i (fun _ => rfl) (block_portA ρ roleOf PG σ' Pt Fam hinj w z r b c o i hne)⟩
    | evenField rr =>
      obtain ⟨h1, h2⟩ := field_portA ρ roleOf lineR PG σ' Pt Fam hinj _ (rr, false) hL (Or.inl ⟨rr, rfl, rfl⟩) z r
        b c o i hne
      exact ⟨conv _ _ _ _ o (fun _ => rfl) h1, conv _ _ _ _ i (fun _ => rfl) h2⟩
    | oddField rr ob =>
      obtain ⟨-, h2⟩ := field_portA ρ roleOf lineR PG σ' Pt Fam hinj _ (rr, !ob) hL
        (Or.inr ⟨rr, ob, rfl, rfl⟩) z r b c o i hne
      exact ⟨nm _ _ (by simp [CompiledRole.output]) _ (coupon_out_eq ρ _) o, conv _ _ _ _ i (fun _ => rfl) h2⟩
    | edge ob =>
      exact ⟨nm _ _ (by simp [CompiledRole.output]) _ (coupon_out_eq ρ _) o,
        nm _ _ (by simp [CompiledRole.input]) _ (coupon_in_eq ρ _) i⟩
    | cap ob =>
      exact ⟨nm _ _ (by simp [CompiledRole.output]) _ (coupon_out_eq ρ _) o,
        nm _ _ (by simp [CompiledRole.input]) _ (coupon_in_eq ρ _) i⟩
    | oddLeaf rr ob =>
      exact ⟨nm _ _ (by simp [CompiledRole.output]) _ (coupon_out_eq ρ _) o,
        nm _ _ (by simp [CompiledRole.input]) _ (coupon_in_eq ρ _) i⟩
    | exch ℓ ob =>
      exact ⟨nm _ _ (by simp [CompiledRole.output, CompiledLetter.ofLine]) _ (coupon_out_eq ρ _) o,
        nm _ _ (by simp [CompiledRole.input, CompiledLetter.ofLine]) _ (coupon_in_eq ρ _) i⟩
    | swap ℓ ℓ' =>
      exact ⟨nm _ _ (by simp [CompiledRole.output, CompiledLetter.ofLine]) _ (coupon_out_eq ρ _) o,
        nm _ _ (by simp [CompiledRole.input, CompiledLetter.ofLine]) _ (coupon_in_eq ρ _) i⟩
  | right x =>
    simp only [soCut, siCut, Fin.addCases_right]
    by_cases hx : x = ρ.letter .even
    · subst hx
      exact hRead z r b c o i hne
    · refine ⟨hQ.wordIn₀_ASec_of_not_mem ρ σ' _ _ o ?_, hQ.wordIn₀_ASec_of_not_mem ρ σ' _ _ i ?_⟩
      · rw [withReaders_output_reader]
        simpa using Ne.symm hx
      · rw [withReaders_input_reader]
        simpa using Ne.symm hx

variable {kt : ℕ}

open Classical in
include hPtA hshift hcoup hinj hL in
/-- **The sector vectors of the nonzero bit blocks of the configured family at the cut are those read off the
configurations** (the hypothesis `hεC` with `εOf := epsOfA qSecA` and `εC := εCut ρ (soCut …) (siCut …)`), given
the sectors carried by the root, the collected blocks and the readers of `A`. -/
theorem epsOfA_cfg_eq_εCut (hσ : Function.Injective σ') (hRoot : hQ.RootSecs ρ σ' Pt roleOf Fam rootSec)
    (hBlock : hQ.BlockSecs ρ σ' Pt roleOf Fam blkSec) (hRead : hQ.ReadSecs ρ σ' Pt roleOf Fam readSec)
    (t : Fin kt → Fin D) (a : RefAtom (withReaders T.signature)) (b c : J₀)
    (j : WordIdx (CQ).dim₀ ((withReaders T.signature).output a.1))
    (i : WordIdx (CQ).dim₀ ((withReaders T.signature).input a.1))
    (h : bitBlk (CQ).sp (liveFam K₀ (hQ.LiveKG ρ σ') (inp := fun a : RefAtom (withReaders T.signature) =>
      (withReaders T.signature).input a.1) (out := fun a => (withReaders T.signature).output a.1)
        (KF (List.ofFn t)) a b c) j i ≠ 0) :
    epsOfA (hQ.qSecA ρ σ' hlA2 hlX2 hσ) (ρ.letter .even) j i =
      εCut ρ (SO) (SI) a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) b c :=
  hQ.epsOfA_eq_εCut ρ σ' hlA2 hlX2 hσ (fun t => KF (List.ofFn t)) (SO) (SI)
    (fun t a b c o i hne => hQ.cfg_ASec ρ σ' tagTr tg Pt hPtA hshift roleOf hcoup hinj lineR hL Fam rootSec readSec
      blkSec hRoot hBlock hRead (List.ofFn t) a b c o i hne) t a b c j i h

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
