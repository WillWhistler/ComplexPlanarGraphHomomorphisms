module

public import SymPlGH.Evaluation.Odd.Record.LegsX.FuseAdjoint
public import SymPlGH.Evaluation.Odd.Record.Legs.ChargedCompile
public import SymPlGH.Evaluation.Odd.Record.FusionCups
public import SymPlGH.Evaluation.Odd.Record.ChargedScalar

@[expose] public section

attribute [local simp] Function.swap

/-!
# The fused leg-expanded charged datum and its inputs

Lemma 15.17 (the readers of a pair), Lemma 15.18.

The pairs `V^v V = l(s, e) l(s, −e)` of the two shores are fused into two letters
(`ResolvedChargedData.pairGrouping`), with given sorts and readers on the pairs (in the application the J points of
Lemma 15.17). The leg expansion of the letter
`l(s, d)` is the word of `legCount d` copies of the fused pair of the shore. This gives:
* the fused datum `X.fused sort reader`, the leg-expanded charged datum with the pairs fused;
* the record compilation over the fused datum with rotations, from one over the charged datum with rotations
  (`ResolvedChargedData.fusedCompilation`): compile, expand the legs, fuse;
* the inputs of Theorem 15.1 on the fused datum (`ResolvedChargedData.fusedInputs`), from the reader
  clauses of the fused
  letters (`FuseData.ReaderLaws`): the letters of the fused pairs have charge `±1`, and the fused datum has the
  reference, passages, cups and caps of the fusion of the charged datum read at the kept letters
  (`ResolvedChargedData.pairFuseK`), whose laws are those of the record datum; the record compilation is that of the
  charged datum (`ResolvedChargedData.compile`);
* for every coupon of the fused datum, an expression with the adjoint value in the datum with rotations: its partner
  coupon (`ResolvedChargedData.fusedAdjoint`, `value_fusedAdjoint`; the expanded datum is closed under adjoints).

On a slot resolution of a code family (`ChargedInputData`) these are the constructions at the data on its resolved
frame.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Record.Legs
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P}

namespace RecordDatum

variable {L : ExactFieldPresentation}

/-- **A datum without coupons**: the reference, letters, passages, readers, cups and caps of `R`. -/
abbrev dropCoupons (R : RecordDatum L) : RecordDatum L :=
  { R with
    coupons := 0
    couponIn := fun c => c.elim0
    couponOut := fun c => c.elim0
    coupon := fun c => c.elim0 }

/-- The laws of a datum do not involve its coupons. -/
theorem dropCoupons_laws {R : RecordDatum L} (laws : R.Laws) : R.dropCoupons.Laws := by
  cases laws; constructor <;> assumption

/-- **The laws of a datum with the passages, cups and caps of a datum with its laws**, and any coupons: the laws do
not involve the coupons. -/
theorem laws_of_fields {T : RecordDatum L} (laws : T.Laws)
    (passage : ∀ a, Matrix (Fin (T.letterDim a) × Fin T.rdim) (Fin T.rdim × Fin (T.letterDim a)) L.K)
    (cup : ∀ a, Matrix (WordIdx T.letterDim [a, T.dual a]) (WordIdx T.letterDim []) L.K)
    (cap : ∀ a, Matrix (WordIdx T.letterDim []) (WordIdx T.letterDim [T.dual a, a]) L.K)
    (hp : passage = T.passage) (hcup : cup = T.cup) (hcap : cap = T.cap) (coupons : ℕ)
    (couponIn couponOut : Fin coupons → List (Fin T.letters))
    (coupon : ∀ c, Matrix (WordIdx T.letterDim (couponOut c)) (WordIdx T.letterDim (couponIn c)) L.K) :
    ({ T with
        passage := passage, cup := cup, cap := cap, coupons := coupons, couponIn := couponIn,
        couponOut := couponOut, coupon := coupon } : RecordDatum L).Laws := by
  subst hp hcup hcap
  cases laws; constructor <;> assumption

end RecordDatum

namespace ChargedInputData

/-- The fused letter of the pair of a shore. -/
def shoreIdx (s : Bool) : Fin 2 := if s then 1 else 0

theorem shoreIdx_eq_one (s : Bool) : decide (shoreIdx s = 1) = s := by
  cases s <;> decide

end ChargedInputData

namespace ResolvedChargedData

variable {D : FramedProductData P Rp} {period : ℕ} [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ]
  {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd)

open ChargedInputData (shoreIdx shoreIdx_eq_one)

/-- The pair `V^v V = l(s, e) l(s, −e)` of the shore of a fused letter (`e = 1` on the shore `true`, `e = −1` on the
shore `false`). -/
abbrev pairOf (k : Fin 2) : List (Fin X.base.letters) := X.table.pairWord (decide (k = 1)) 1

theorem revDual_pairOf (k : Fin 2) : X.base.revDual (X.pairOf k) = X.pairOf k :=
  X.table.revDual_pairWord _ 1

theorem flatWords_replicate (s : Bool) : ∀ m : ℕ,
    RecordDatum.flatWords X.pairOf (List.replicate m (shoreIdx s)) = X.table.pairWord s m
  | 0 => rfl
  | m + 1 => by
    rw [List.replicate_succ, RecordDatum.flatWords]
    change X.table.pairWord (decide (shoreIdx s = 1)) 1 ++ _ = _
    rw [shoreIdx_eq_one, flatWords_replicate s m]
    rfl

section Sys

variable (srt : Fin 2 → X.base.sorts) (rs : (k : Fin 2) → ReaderSystem X.base.slots (srt k))
  (reader : ∀ k, Fin (rs k).n →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k)) X.L.K)

/-- **The words of the leg expansion as words of the two fused pairs** (for Lemma 15.17). -/
def pairGroupingSys : RecordDatum.Grouping (X.bendExpansion X.legExpansion) where
  n := 2
  fw := X.pairOf
  fdual := id
  fw_dual k := (X.revDual_pairOf k).symm
  fdual_fdual _ := rfl
  sort := srt
  readerSys := rs
  reader := reader
  g a := List.replicate (ExpansionTable.legCount (Charged.dletterEquiv period a).2)
    (shoreIdx (Charged.dletterEquiv period a).1)
  hg _ := X.flatWords_replicate _ _

/-- **The fused leg-expanded charged datum**: the pairs `V^v V` of the expanded datum fused into letters. -/
abbrev fusedSys : RecordDatum X.L := (X.pairGroupingSys srt rs reader).fused

theorem fused_dual_dualSys : ∀ a, (X.fusedSys srt rs reader).dual ((X.fusedSys srt rs reader).dual a) = a :=
  fun _ => rfl

theorem pairGrouping_word_ne_nilSys (a : Fin (Charged.dLetters period)) :
    (X.pairGroupingSys srt rs reader).g a ≠ [] := by
  show List.replicate _ _ ≠ []
  have := ExpansionTable.legCount_pos (N := period) (Charged.dletterEquiv period a).2
  intro h
  rw [List.replicate_eq_nil_iff] at h
  omega

/-- **The leg expansion followed by the fusion** as a leg expansion into the fused datum with rotations. -/
def fusedLegMapSys : (X.base.bendDatum X.base_dual_dual).LegMapTo
    ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)) :=
  (X.pairGroupingSys srt rs reader).legMapTo (X.bendExpansion_isometric X.legExpansion_isometric)
    (X.pairGrouping_word_ne_nilSys srt rs reader)

/-- The table of the words of fused letters, as letter codes. -/
def fusedWordTableSys : List (List ℕ) :=
  List.ofFn fun a : Fin (Charged.dLetters period) => ((X.pairGroupingSys srt rs reader).g a).map Fin.val

theorem fusedWordTable_specSys :
    LegsX.WordTable (word := (X.fusedLegMapSys srt rs reader).word) (X.fusedWordTableSys srt rs reader) := by
  intro a
  have ha : a.val < Charged.dLetters period := a.2
  simp only [fusedWordTableSys, List.getD_eq_getElem?_getD, List.getElem?_ofFn, ha, dite_true, Option.getD_some]
  rfl

variable {ι : D.presentation.field.K →ₐ[ℚ] X.L.K} {root : X.L.K}

/-- **Compile on the charged datum, expand the legs, fuse the pairs** (for Lemma 15.17). -/
def fusedCompilationSys
    (C : ReadRecordCompilationProgram (period := period) ι (X.base.bendDatum X.base_dual_dual) root) :
    ReadRecordCompilationProgram (period := period) ι
      ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)) root :=
  C.expandTo (X.fusedLegMapSys srt rs reader) (X.fusedWordTableSys srt rs reader)
    (X.fusedWordTable_specSys srt rs reader)

/-- The words of the fused pairs: `l(s, e) l(s, −e)` on the shore `s`. -/
theorem pairOf_eq (j : Fin 2) : X.pairOf j =
    [Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1))),
      Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDegV period (decide (j = 1)))] :=
  rfl

/-- **The letters of the fused pairs have charge `±1`** (Lemma 15.17: the letters `V^v`, `V`). -/
theorem pairOf_kept (j : Fin 2) : ∀ b ∈ X.pairOf j, Charged.IsKeptD period b := by
  rw [X.pairOf_eq j]
  generalize decide (j = 1) = s
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · cases s
    · exact Charged.isKeptD_negOne period _
    · exact Charged.isKeptD_one period _
  · rcases List.mem_singleton.mp hb with rfl
    cases s
    · exact Charged.isKeptD_one period _
    · exact Charged.isKeptD_negOne period _

/-- The charged datum read at the kept letters, without its coupons. -/
abbrev baseKC : RecordDatum X.L := X.baseK.dropCoupons

theorem baseKC_laws : X.baseKC.Laws := RecordDatum.dropCoupons_laws X.baseK_laws

/-- **The fused pairs on the charged datum read at the kept letters**: the words, sorts and readers of the fused
letters, with no coupons. -/
abbrev pairFuseKSys : X.baseKC.FuseData where
  n := 2
  word := X.pairOf
  dual := id
  word_dual k := (X.revDual_pairOf k).symm
  sort := srt
  readerSys := rs
  reader := reader
  couponIn c := c.elim0
  couponOut c := c.elim0
  couponIn_flat c := c.elim0
  couponOut_flat c := c.elim0

/-- The nested cups of a word of letters of charge `±1` are those of the charged datum. -/
theorem cupMat_kept : ∀ w : List (Fin (Charged.dLetters period)), (∀ b ∈ w, Charged.IsKeptD period b) →
    X.baseKC.cupMat w = ((X.base.bendDatum X.base_dual_dual).expandAdj (X.bendExpansion X.legExpansion)).cupMat w
  | [], _ => rfl
  | a :: w, hw => by
    ext x y
    exact congrArg₂ (fun u v => u * v)
      (congrFun (congrFun (X.baseK_cup (hw a List.mem_cons_self)) (x.1, ((X.baseKC.revSplit a w y).2, ()))) ())
      (congrFun (congrFun (cupMat_kept w fun b hb => hw b (List.mem_cons_of_mem a hb)) x.2)
        (X.baseKC.revSplit a w y).1)

/-- The nested caps of a word of letters of charge `±1` are those of the charged datum. -/
theorem capMat_kept : ∀ w : List (Fin (Charged.dLetters period)), (∀ b ∈ w, Charged.IsKeptD period b) →
    X.baseKC.capMat w = ((X.base.bendDatum X.base_dual_dual).expandAdj (X.bendExpansion X.legExpansion)).capMat w
  | [], _ => rfl
  | a :: w, hw => by
    ext y x
    exact congrArg₂ (fun u v => u * v)
      (congrFun (congrFun (capMat_kept w fun b hb => hw b (List.mem_cons_of_mem a hb)) (X.baseKC.revSplit a w y).1)
        x.2)
      (congrFun (congrFun (X.baseK_cap (hw a List.mem_cons_self)) ()) ((X.baseKC.revSplit a w y).2, (x.1, ())))

/-- The passages of the fused letters are those of the fusion at the kept letters. -/
theorem fusedK_passageSys (j : Fin 2) :
    (X.baseKC.fuse (X.pairFuseKSys srt rs reader)).passage j = (X.fusedSys srt rs reader).passage j := by
  ext p q
  exact congrFun (congrFun (wordC_congr (X.pairOf j) fun b hb => X.baseK_passage (X.pairOf_kept j b hb)) _) _

theorem fusedK_cupSys (j : Fin 2) :
    (X.baseKC.fuse (X.pairFuseKSys srt rs reader)).cup j = (X.fusedSys srt rs reader).cup j := by
  funext x u
  exact congrFun (congrFun (X.cupMat_kept (X.pairOf j) (X.pairOf_kept j)) _) _

theorem fusedK_capSys (j : Fin 2) :
    (X.baseKC.fuse (X.pairFuseKSys srt rs reader)).cap j = (X.fusedSys srt rs reader).cap j := by
  funext u y
  exact congrFun (congrFun (X.capMat_kept (X.pairOf j) (X.pairOf_kept j)) _) _

theorem fusedK_rightActSys (j : Fin 2) :
    (X.baseKC.fuse (X.pairFuseKSys srt rs reader)).rightAct j = (X.fusedSys srt rs reader).rightAct j := by
  unfold RecordDatum.rightAct
  rw [X.fusedK_passageSys srt rs reader j]
  rfl

/-- The reader clauses of the fused letters at the fusion at the kept letters. -/
theorem pairFuseK_readerLawsSys (hR : ((X.pairGroupingSys srt rs reader).fuseData).ReaderLaws) :
    (X.pairFuseKSys srt rs reader).ReaderLaws where
  reader_left := hR.reader_left
  reader_right a i := by
    rw [X.fusedK_rightActSys srt rs reader a]
    exact hR.reader_right a i
  reader_herm := hR.reader_herm
  reader_orth := hR.reader_orth
  reader_sum := hR.reader_sum
  reader_slotAction := hR.reader_slotAction

/-- **The laws of the fused datum**, from the reader clauses of the fused letters: those of the fusion of the charged
datum read at the kept letters, with the same reference, passages, cups and caps. -/
theorem fused_lawsSys (hR : ((X.pairGroupingSys srt rs reader).fuseData).ReaderLaws) :
    (X.fusedSys srt rs reader).Laws :=
  RecordDatum.laws_of_fields
    (RecordDatum.fuse_laws_of_readers _ X.baseKC_laws (X.pairFuseK_readerLawsSys srt rs reader hR))
    (X.fusedSys srt rs reader).passage (X.fusedSys srt rs reader).cup (X.fusedSys srt rs reader).cap
    (funext (X.fusedK_passageSys srt rs reader)).symm (funext (X.fusedK_cupSys srt rs reader)).symm
    (funext (X.fusedK_capSys srt rs reader)).symm (X.fusedSys srt rs reader).coupons (X.fusedSys srt rs reader).couponIn
    (X.fusedSys srt rs reader).couponOut (X.fusedSys srt rs reader).coupon

theorem fused_snakeSys : (X.fusedSys srt rs reader).Snake :=
  RecordDatum.fuse_snake _ (RecordDatum.expandAdj_snake _ (RecordDatum.bendDatum_snake _ _
    (chargedResolvedLift_snake period _ _ X.fields X.block X.invRoot X.seed letterSort Fr Lt lrd X.h X.e X.L X.f X.conj
      X.hf)))

/-- The number of codes of the slot permutations and the reader slots of the fused datum. -/
def fusedCodeCountSys : ℕ :=
  Fintype.card ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).Perms +
    ∑ a, ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).readerCount a + 1

/-- **The inputs of Theorem 15.1 on the fused leg-expanded charged datum.** -/
def fusedInputsSys (hR : ((X.pairGroupingSys srt rs reader).fuseData).ReaderLaws) :
    OddRecordInputs D period where
  L := X.L
  ι := X.ι
  base := X.fusedSys srt rs reader
  baseLaws := X.fused_lawsSys srt rs reader hR
  dual_dual := X.fused_dual_dualSys srt rs reader
  snake := X.fused_snakeSys srt rs reader
  root := X.root
  compile P := (X.compile P).map (X.fusedCompilationSys srt rs reader)
  d := X.fusedCodeCountSys srt rs reader
  hd := Nat.succ_pos _
  code := (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by unfold fusedCodeCountSys; omega))
  hr a := by
    unfold fusedCodeCountSys
    have := Finset.single_le_sum (f := fun a =>
      ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).readerCount a)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    omega

/-- **The expression with the adjoint value of a coupon of the fused datum** (Section 15): its partner coupon. -/
def fusedAdjointSys
    (k : Fin ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).signature.coupons)
    (hk : k.val < (X.fusedSys srt rs reader).coupons) :
    Expr ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).signature
      (((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).signature.output k)
      (((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).signature.input k) :=
  (X.pairGroupingSys srt rs reader).fusedAdjoint k hk

/-- **The partner coupon has the adjoint value.** -/
theorem value_fusedAdjointSys
    (k : Fin ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).signature.coupons)
    (hk : k.val < (X.fusedSys srt rs reader).coupons) :
    Expr.value ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).letterDim
        ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).signatureMat
          (X.fusedAdjointSys srt rs reader k hk) =
      ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).adj
        (((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).signatureMat k) :=
  (X.pairGroupingSys srt rs reader).value_fusedAdjoint (ExpansionTable.conj_conj_of_embedding X.hconj) k hk

end Sys

section Coarse

variable (srt : Fin 2 → X.base.sorts)
  (reader : ∀ k, Fin (X.base.slots (srt k)) →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k)) X.L.K)

/-- The readers of the fused pairs at the slots of their sorts. -/
abbrev coarseSys : (k : Fin 2) → ReaderSystem X.base.slots (srt k) := fun k =>
  ReaderSystem.ofSort X.base.slots (srt k)

variable {ι : D.presentation.field.K →ₐ[ℚ] X.L.K} {root : X.L.K}

/-- **The words of the leg expansion as words of the two fused pairs** (Lemma 15.17). -/
abbrev pairGrouping : RecordDatum.Grouping (X.bendExpansion X.legExpansion) :=
  X.pairGroupingSys srt (X.coarseSys srt) reader

/-- **The fused leg-expanded charged datum**: the pairs `V^v V` of the expanded datum fused into letters. -/
abbrev fused : RecordDatum X.L :=
  X.fusedSys srt (X.coarseSys srt) reader

theorem fused_dual_dual : ∀ a, (X.fused srt reader).dual ((X.fused srt reader).dual a) = a :=
  X.fused_dual_dualSys srt (X.coarseSys srt) reader

/-- **The laws of the fused datum**, from the reader clauses of the fused letters: those of the fusion of the charged
datum read at the kept letters, with the same reference, passages, cups and caps. -/
theorem fused_laws (hR : ((X.pairGrouping srt reader).fuseData).ReaderLaws) :
    (X.fused srt reader).Laws :=
  X.fused_lawsSys srt (X.coarseSys srt) reader hR

theorem fused_snake : (X.fused srt reader).Snake :=
  X.fused_snakeSys srt (X.coarseSys srt) reader

/-- **The inputs of Theorem 15.1 on the fused leg-expanded charged datum.** -/
abbrev fusedInputs (hR : ((X.pairGrouping srt reader).fuseData).ReaderLaws) :
    OddRecordInputs D period :=
  X.fusedInputsSys srt (X.coarseSys srt) reader hR

/-- **The expression with the adjoint value of a coupon of the fused datum** (Section 15): its partner coupon. -/
abbrev fusedAdjoint (k : Fin ((X.fused srt reader).bendDatum (X.fused_dual_dual srt reader)).signature.coupons)
    (hk : k.val < (X.fused srt reader).coupons) :
    Expr ((X.fused srt reader).bendDatum (X.fused_dual_dual srt reader)).signature
      (((X.fused srt reader).bendDatum (X.fused_dual_dual srt reader)).signature.output k)
      (((X.fused srt reader).bendDatum (X.fused_dual_dual srt reader)).signature.input k) :=
  X.fusedAdjointSys srt (X.coarseSys srt) reader k hk

/-- **The partner coupon has the adjoint value.** -/
theorem value_fusedAdjoint
    (k : Fin ((X.fused srt reader).bendDatum (X.fused_dual_dual srt reader)).signature.coupons)
    (hk : k.val < (X.fused srt reader).coupons) :
    Expr.value ((X.fused srt reader).bendDatum (X.fused_dual_dual srt reader)).letterDim
        ((X.fused srt reader).bendDatum (X.fused_dual_dual srt reader)).signatureMat (X.fusedAdjoint srt reader k hk) =
      ((X.fused srt reader).bendDatum (X.fused_dual_dual srt reader)).adj
        (((X.fused srt reader).bendDatum (X.fused_dual_dual srt reader)).signatureMat k) :=
  X.value_fusedAdjointSys srt (X.coarseSys srt) reader k hk

end Coarse

end ResolvedChargedData

namespace ChargedInputData

variable {D : FramedProductData P Rp} {period : ℕ} [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ]
  {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k}
  {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a)}
  (X : ChargedInputData D period R V W letterSort rd)

/-- The pair `V^v V = l(s, e) l(s, −e)` of the shore of a fused letter (`e = 1` on the shore `true`, `e = −1` on the
shore `false`). -/
abbrev pairOf (k : Fin 2) : List (Fin X.base.letters) := X.toResolved.pairOf k

theorem revDual_pairOf (k : Fin 2) : X.base.revDual (X.pairOf k) = X.pairOf k := X.toResolved.revDual_pairOf k

theorem flatWords_replicate (s : Bool) : ∀ m : ℕ,
    RecordDatum.flatWords X.pairOf (List.replicate m (shoreIdx s)) = X.table.pairWord s m :=
  X.toResolved.flatWords_replicate s

variable (srt : Fin 2 → X.base.sorts)
  (reader : ∀ k, Fin (X.base.slots (srt k)) →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k)) X.L.K)

/-- **The words of the leg expansion as words of the two fused pairs** (Lemma 15.17). -/
abbrev pairGrouping : RecordDatum.Grouping (X.bendExpansion X.legExpansion) := X.toResolved.pairGrouping srt reader

/-- **The fused leg-expanded charged datum**: the pairs `V^v V` of the expanded datum fused into letters. -/
abbrev fused : RecordDatum X.L := X.toResolved.fused srt reader

theorem fused_dual_dual : ∀ a, (X.fused srt reader).dual ((X.fused srt reader).dual a) = a := fun _ => rfl

variable {ι : D.presentation.field.K →ₐ[ℚ] X.L.K} {root : X.L.K}

/-- The laws of the fused datum, from the reader clauses of the fused letters. -/
theorem fused_laws (hR : ((X.pairGrouping srt reader).fuseData).ReaderLaws) :
    (X.fused srt reader).Laws :=
  X.toResolved.fused_laws srt reader hR

theorem fused_snake : (X.fused srt reader).Snake := X.toResolved.fused_snake srt reader

/-- **The inputs of Theorem 15.1 on the fused leg-expanded charged datum.** -/
abbrev fusedInputs (hR : ((X.pairGrouping srt reader).fuseData).ReaderLaws) :
    OddRecordInputs D period :=
  X.toResolved.fusedInputs srt reader hR

/-- **The expression with the adjoint value of a coupon of the fused datum** (Section 15): its partner coupon. -/
abbrev fusedAdjoint (k : Fin ((X.fused srt reader).bendDatum (X.fused_dual_dual srt reader)).signature.coupons)
    (hk : k.val < (X.fused srt reader).coupons) :
    Expr ((X.fused srt reader).bendDatum (X.fused_dual_dual srt reader)).signature
      (((X.fused srt reader).bendDatum (X.fused_dual_dual srt reader)).signature.output k)
      (((X.fused srt reader).bendDatum (X.fused_dual_dual srt reader)).signature.input k) :=
  X.toResolved.fusedAdjoint srt reader k hk

/-- **The partner coupon has the adjoint value.** -/
theorem value_fusedAdjoint
    (k : Fin ((X.fused srt reader).bendDatum (X.fused_dual_dual srt reader)).signature.coupons)
    (hk : k.val < (X.fused srt reader).coupons) :
    Expr.value ((X.fused srt reader).bendDatum (X.fused_dual_dual srt reader)).letterDim
        ((X.fused srt reader).bendDatum (X.fused_dual_dual srt reader)).signatureMat (X.fusedAdjoint srt reader k hk) =
      ((X.fused srt reader).bendDatum (X.fused_dual_dual srt reader)).adj
        (((X.fused srt reader).bendDatum (X.fused_dual_dual srt reader)).signatureMat k) :=
  X.toResolved.value_fusedAdjoint srt reader k hk

end ChargedInputData

end SymPlGH.Evaluation.Odd.Record
