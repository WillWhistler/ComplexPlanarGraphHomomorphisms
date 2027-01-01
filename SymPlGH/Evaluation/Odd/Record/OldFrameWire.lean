module

public import SymPlGH.Evaluation.Odd.Record.OldFrameRoot
public import SymPlGH.Evaluation.Odd.Record.Wire.WireDatum
public import SymPlGH.Evaluation.Odd.Record.ComplexDatumLift

@[expose] public section

attribute [local simp] Function.swap

/-!
# The wire letters at the datum on old letters (Section 15)

Section 15 (head: `S := eF_A(V)`, `S_c := z_c F_R(V)`; the positive bends of the opened
carriers are standard for the canonical module traces; the physical pairs `V^v ⊗ V`), Lemma 13.19.

The wire `V` of Section 15 is a carrier of the code family, `cV: F.Carrier (Fin d)`, with its mate `cVd` for `V^v`: the
passage of every code through `V^v` is the transposed passage through `V`. Opened over the reference of the slot
resolution, the two carriers are the letters of a datum on two old letters (`wireDatum`): the passages are the
compressed cables, the readers are the opened readers of the natural actions of `V` and `V^v`, the cups and caps are
the genuine ones, the root and the reading are those of the datum on the old letters. Its laws are those of every
datum on old letters (`oldFrameDatumAt_laws`), and lifted through `f` they hold in the field. The wire letters of the
datum on the old letters (`oldFrameWire`) are the two letters of the lifted wire datum: the reference, the product,
the unit and the slot action of both data are those of the slot resolution, so the clauses of the wire letters are
the clauses of the lifted wire datum at its two letters.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) (d : ℕ) (cV cVd : F.Carrier (Fin d)) (sV sVd : σ)

/-- The carriers of the two wire letters, `V` and `V^v`. -/
abbrev wireCarriers : ∀ x : Fin 2, F.Carrier (Fin ((fun _ : Fin 2 => d) x)) := ![cV, cVd]

/-- The duals of the two wire letters. -/
abbrev wireDualIdx : Fin 2 → Fin 2 := ![1, 0]

/-- **The inputs of the wire datum**: the sorts of `V` and `V^v`, the genuine cups and caps, no coupons. -/
def wireInputs :
    EvenRecordInputs F (EvenLetterFamily.ofOld 2 (fun _ => d) (wireCarriers d cV cVd) wireDualIdx) k where
  slots := F.slotCount sort
  slotAction := R.α
  letterSort := ![sV, sVd]
  reader _ _ := 0
  coupons := 0
  couponIn := Fin.elim0
  couponOut := Fin.elim0
  coupon c := c.elim0
  cup _ := fun p _ => if Fin.val p.2.1 = Fin.val p.1 then 1 else 0
  cap _ := fun _ p => if Fin.val p.1 = Fin.val p.2.1 then 1 else 0
  root _ := 0
  reading _ := 0

/-- The readers of the natural actions of `V` and `V^v`. -/
def wireReaders (rV : F.Reader cV sV) (rVd : F.Reader cVd sVd) :
    ∀ a, F.Reader (wireCarriers d cV cVd a) ((wireInputs R d cV cVd sV sVd).letterSort a) :=
  Fin.cases rV (Fin.cases rVd fun j => j.elim0)

/-- **The datum of the two wire letters** on the reference of the slot resolution, rooted at `h` and read at `e`. -/
abbrev wireDatum (rV : F.Reader cV sV) (rVd : F.Reader cVd sVd) (h e : Fin k → ℂ) : ComplexRecordData :=
  oldFrameDatumAt R 2 (fun _ => d) (wireCarriers d cV cVd) wireDualIdx (wireInputs R d cV cVd sV sVd)
    (wireReaders R d cV cVd sV sVd rV rVd) h e

variable {letters : ℕ} {oldDim : Fin letters → ℕ} {carrier : ∀ x, F.Carrier (Fin (oldDim x))}
  {dual : Fin letters → Fin letters}
  {I : EvenRecordInputs F (EvenLetterFamily.ofOld letters oldDim carrier dual) k}
  {rd : ∀ a, F.Reader (carrier a) (I.letterSort a)} (L : ExactFieldPresentation) (f : ℂ → L.K)
  (conj : L.K →+* L.K) (rV : F.Reader cV sV) (rVd : F.Reader cVd sVd) (h e : Fin k → ℂ)

/-! ## The laws -/

/-- A wire letter is `V` or `V^v`. -/
theorem wire_mem_cases {L' : ExactFieldPresentation} {R' : RecordDatum L'} {a : Fin (R'.letters + 2)}
    (ha : a ∈ [(wire : Fin (R'.letters + 2)), wireDual]) : a = wire ∨ a = wireDual := by
  simpa using ha

variable (hfW : ∀ z ∈ (wireDatum R d cV cVd sV sVd rV rVd h e).entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))

end SymPlGH.Evaluation.Odd.Record
