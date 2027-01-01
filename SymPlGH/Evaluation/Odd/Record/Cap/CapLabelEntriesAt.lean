module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapFoldTrackAt
public import SymPlGH.Evaluation.Odd.Record.EntriesProgramAt
public import SymPlGH.Evaluation.Odd.Record.Cap.CapLabelEntries

/-!
# The entries of the fold of the ambient vector of a label at the members of a family

Lemma 15.24 (the cap system read in the labels by `⟨P e_i, g_j⟩ = ⟨e_i, g_j⟩`), Lemmas 15.17 and 15.24.

The fold of the ambient vector of a label `ℓ` runs on the tree of intervals of the fold of the cap system, with the same
keys and members; only the vectors of its leaves and the vector schemes of its joins differ. Its preorder entries are
read from those of the fold along any track of the same tree (`PhaseWire.relabelEntriesAt`): a leaf entry keeps its
member code and its pieces with their class codes and takes the values of the leaf at its member at the coefficient
rows of the label read at the position of its pieces (`VerShared.labelRows`); a join entry takes the scheme of
the track of one ambient vector (`VerificationData.vschA`) (`PhaseWire.relabel_preEntriesAt`). As a program, the
position of the pieces of an entry is the number of pieces of the entries before it (`PhaseWire.relabelProgramAt`,
`PhaseWire.relabelProgramAt_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinCore JoinProg KeyProg CombProg
open scoped BigOperators

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseWire

open VerificationData (EntryU x₀U joinEntryU codesAt entryChunk vschA chunkP entryUBits entryCtxBits)
open VerShared (VTrack labelRows length_labelRows rowsCoeff_labelRows labelRowsP labelRowsP_run ambTrack dim_ambTrack)

variable {V : VerShared R laws} {A : PhaseAction V}

/-! ## The entries of the fold of a label -/

section Entries

variable (Wa : PhaseWire A) (F : PhaseFamily A) {M : ℕ} (eι : F.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

/-- **The entry of the fold of the ambient vector of a label** read from an entry at the same node, the pieces of the
entry starting at the position `s`: the values of a leaf at its member code at the rows of the label, the scheme of one
ambient vector at a join. -/
def relabelEntryAt (ℓ : List (ℕ × ℕ)) (s : ℕ) (e : EntryU L.K) : EntryU L.K :=
  if e.1.1 then ((true, ((leafProgramAt Wa F eι (Γ₀ ++ lineUnits R)).run ((e.1.2.2.2.map Prod.fst, e.1.2.2.1),
      V.labelRows ℓ s e.1.2.2.2), e.1.2.2)), ([], ([], ([], 0))))
  else joinEntryU (vschA R Γ₀)

/-- The relabelled entry of a leaf, at the members of a family, is a leaf entry holding the run of
    the leaf program on the chunk and its label rows, with an empty join datum. -/
theorem relabelEntryAt_leaf (ℓ : List (ℕ × ℕ)) (s : ℕ) (x : NodeVal L.K) (m : ℕ) (chunk : List (ℕ × ℕ))
    (jd : JoinData L.K) :
    relabelEntryAt Wa F eι Γ₀ ℓ s ((true, (x, (m, chunk))), jd) =
      ((true, ((leafProgramAt Wa F eι (Γ₀ ++ lineUnits R)).run ((chunk.map Prod.fst, m), V.labelRows ℓ s chunk),
        (m, chunk))), ([], ([], ([], 0)))) :=
  rfl

/-- The relabelled entry of a join, at the members of a family, is the join entry of the scheme. -/
theorem relabelEntryAt_join (ℓ : List (ℕ × ℕ)) (s : ℕ) (x : NodeVal L.K × (ℕ × List (ℕ × ℕ)))
    (jd : JoinData L.K) : relabelEntryAt Wa F eι Γ₀ ℓ s ((false, x), jd) = joinEntryU (vschA R Γ₀) :=
  rfl

/-- **The entries of the fold of the ambient vector of a label** from the entries of a fold on the same tree, the
pieces of the first entry starting at the position `s`. -/
def relabelEntriesAt (ℓ : List (ℕ × ℕ)) : ℕ → List (EntryU L.K) → List (EntryU L.K)
  | _, [] => []
  | s, e :: es => relabelEntryAt Wa F eι Γ₀ ℓ s e :: relabelEntriesAt ℓ (s + (entryChunk e).length) es

/-- Relabelling entries commutes with concatenation, at the members of a family. -/
theorem relabelEntriesAt_append (ℓ : List (ℕ × ℕ)) : ∀ (s : ℕ) (P Q : List (EntryU L.K)),
    relabelEntriesAt Wa F eι Γ₀ ℓ s (P ++ Q) = relabelEntriesAt Wa F eι Γ₀ ℓ s P ++
      relabelEntriesAt Wa F eι Γ₀ ℓ (s + (P.map fun e => (entryChunk e).length).sum) Q
  | s, [], Q => by simp [relabelEntriesAt]
  | s, e :: P, Q => by
    rw [List.cons_append, relabelEntriesAt, relabelEntriesAt, relabelEntriesAt_append ℓ _ P Q, List.cons_append]
    simp only [List.map_cons, List.sum_cons, Nat.add_assoc]

/-- **The pieces of the entries of the fold along a track are the pieces of its word.** -/
theorem chunks_preEntries_jvOfTrack : ∀ (i : F.ι) (s : ℕ) {t : ITree V.pieces} (S : VTrack (V := V) t),
    (((Wa.jvOfTrack F eι Γ₀ gc i s S).preEntries (x₀U L.K)).map fun e => (entryChunk e).length).sum =
      t.word.length
  | i, s, _, .leaf U k cf => by
    rw [jvOfTrack_leaf]
    simp only [JVTreeX.preEntries, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      entryChunk]
    exact length_extAt F eι gc i s U
  | i, s, _, .node (l := l) a b k κ => by
    rw [jvOfTrack_node]
    simp only [JVTreeX.preEntries, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
      chunks_preEntries_jvOfTrack i s a, chunks_preEntries_jvOfTrack _ _ b, ITree.word_node, List.length_append]
    simp [entryChunk, x₀U]

variable {Wa F eι Γ₀ gc}

/-- **The entries of the fold of the ambient vector of a label are read from those of the fold along any track of the
same tree** (Section 15), on a tree of intervals whose leaves have at most one piece. -/
theorem relabel_preEntriesAt (ℓ : List (ℕ × ℕ)) : ∀ (i : F.ι) (s : ℕ) {t : ITree V.pieces}
    (S : VTrack (V := V) t), t.SmallLeaves →
    relabelEntriesAt Wa F eι Γ₀ ℓ s ((Wa.jvOfTrack F eι Γ₀ gc i s S).preEntries (x₀U L.K)) =
      (Wa.jvOfTrack F eι Γ₀ gc i s (V.ambTrack [ℓ] t s)).preEntries (x₀U L.K)
  | i, s, _, .leaf U k cf, hsm => by
    have hU : U.length ≤ 1 := hsm
    have hfst : ((U.map Fin.val).zip (codesAt gc s U.length)).map Prod.fst = U.map Fin.val :=
      List.map_fst_zip (by simp [codesAt])
    have hval : (leafProgramAt Wa F eι (Γ₀ ++ lineUnits R)).run
        ((((U.map Fin.val).zip (codesAt gc s U.length)).map Prod.fst, (eι i).val),
          V.labelRows ℓ s ((U.map Fin.val).zip (codesAt gc s U.length))) =
        Wa.leafValAt F (Γ₀ ++ lineUnits R) i U [ℓ].length
          (fun j q => V.ambLeafCoeff U (([ℓ].getD j []).drop s) q) := by
      rw [hfst, leafProgramAt_run eι (Γ₀ ++ lineUnits R) i hU, length_labelRows]
      refine leafValAt_congr (Γ₀ ++ lineUnits R) i U 1 fun e he q hq => ?_
      obtain rfl : e = 0 := by omega
      exact rowsCoeff_labelRows ℓ s gc hU q hq
    rw [jvOfTrack_leaf]
    show [relabelEntryAt Wa F eι Γ₀ ℓ s ((true, (Wa.leafValAt F (Γ₀ ++ lineUnits R) i U k cf,
        extAt F eι gc i s U)), ([], ([], ([], 0))))] =
      [((true, (Wa.leafValAt F (Γ₀ ++ lineUnits R) i U [ℓ].length
        (fun j q => V.ambLeafCoeff U (([ℓ].getD j []).drop s) q), extAt F eι gc i s U)), ([], ([], ([], 0))))]
    rw [relabelEntryAt_leaf]
    exact congrArg (fun v => [((true, (v, extAt F eι gc i s U)),
      (([] : List (List Term)), (([] : List (List (VTerm L.K))), (([] : List ℕ), 0))))]) hval
  | i, s, _, .node (l := l) (r := r) a b k κ, hsm => by
    have IHa := relabel_preEntriesAt ℓ i s a hsm.1
    have IHb := relabel_preEntriesAt ℓ (F.nextMember i l.word) (s + l.word.length) b hsm.2
    have hca := chunks_preEntries_jvOfTrack Wa F eι Γ₀ gc i s a
    rw [jvOfTrack_node]
    simp only [JVTreeX.preEntries]
    rw [relabelEntriesAt, relabelEntriesAt_append, relabelEntryAt_join,
      show (entryChunk (((false, x₀U L.K), ([], (trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length
        (Fintype.card R.Reg) k a.dim b.dim κ, ([], 0)))) : EntryU L.K)).length = 0 from rfl, Nat.add_zero, IHa, hca,
      IHb]
    show _ = (Wa.jvOfTrack F eι Γ₀ gc i s (VTrack.node (V.ambTrack [ℓ] l s)
      (V.ambTrack [ℓ] r (s + l.word.length)) [ℓ].length fun i c₁ c₂ => if c₁ = i ∧ c₂ = i then 1 else 0)).preEntries
        (x₀U L.K)
    rw [jvOfTrack_node, dim_ambTrack, dim_ambTrack]
    rfl

/-- **The entries of the fold of a label at every position**: the entry at `t` read at the position of the pieces of
the entries before it. -/
theorem relabelEntriesAt_eq_range (ℓ : List (ℕ × ℕ)) (d : EntryU L.K) : ∀ (s : ℕ) (es : List (EntryU L.K)),
    relabelEntriesAt Wa F eι Γ₀ ℓ s es = (List.range es.length).map fun t =>
      relabelEntryAt Wa F eι Γ₀ ℓ (s + ((es.take t).map entryChunk).flatten.length) (es[t]?.getD d)
  | _, [] => rfl
  | s, e :: es => by
    rw [relabelEntriesAt, relabelEntriesAt_eq_range ℓ d _ es, List.length_cons, List.range_succ_eq_map,
      List.map_cons, List.map_map]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, List.take_succ_cons, List.map_cons, List.flatten_cons, List.length_append,
      List.getElem?_cons_succ, Nat.add_assoc]

end Entries

/-! ## The program -/

section Program

variable (Wa : PhaseWire A) (F : PhaseFamily A) {M : ℕ} (eι : F.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K))

/-- **The entry of the fold of a label as a program** (`relabelEntryAt`), on the label, the position of the pieces of
the entry and the entry. -/
def relabelEntryAtProgram : Program (List (ℕ × ℕ) × (ℕ × EntryU (recPres L).K)) (EntryU (recPres L).K)
    (prodBitEncoding PL (prodBitEncoding NB (entryUBits L))) (entryUBits L) :=
  let I := prodBitEncoding PL (prodBitEncoding NB (entryUBits L))
  let ℓ : Program _ (List (ℕ × ℕ)) I PL := projectFirst PL _
  let s : Program _ ℕ I NB := (projectFirst NB (entryUBits L)).comp (projectSecond PL _)
  let e : Program _ (EntryU (recPres L).K) I (entryUBits L) :=
    (projectSecond NB (entryUBits L)).comp (projectSecond PL _)
  let head := (projectFirst _ (joinDataBits (recPres L))).comp e
  let flag := (projectFirst BB _).comp head
  let ctx := (projectSecond (nodeValBits (recPres L)) entryCtxBits).comp ((projectSecond BB _).comp head)
  let m := (projectFirst NB PL).comp ctx
  let chunk := (projectSecond NB PL).comp ctx
  let rows := (V.labelRowsP).comp (ℓ.fanout (s.fanout chunk))
  let val := (leafProgramAt Wa F eι (Γ₀ ++ lineUnits R)).comp
    ((((mapFramedList (projectFirst NB NB)).comp chunk).fanout m).fanout rows)
  let leafE := ((constant I BB true).fanout (val.fanout ctx)).fanout
    (constant I (joinDataBits (recPres L)) ([], ([], ([], 0))))
  let joinE := constant I (entryUBits L) (joinEntryU (vschA R Γ₀))
  (selectByBool (entryUBits L)).comp (flag.fanout (leafE.fanout joinE))

/-- The relabelling program computes the relabelled entry, at the members of a family. -/
theorem relabelEntryAtProgram_run (ℓ : List (ℕ × ℕ)) (s : ℕ) (e : EntryU L.K) :
    (relabelEntryAtProgram Wa F eι Γ₀).run (ℓ, (s, e)) = relabelEntryAt Wa F eι Γ₀ ℓ s e := by
  obtain ⟨⟨flag, x, m, chunk⟩, jd⟩ := e
  simp only [relabelEntryAtProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, selectByBool_run, mapFramedList_run, labelRowsP_run]
  cases flag <;> rfl

/-- **The entries of the fold of a label as a program** (`relabelEntriesAt` from the position `0`): the entry at `t`
read at the number of pieces of the entries before it. -/
def relabelProgramAt : Program (List (ℕ × ℕ) × List (EntryU (recPres L).K)) (List (EntryU (recPres L).K))
    (prodBitEncoding PL (listBitEncoding (entryUBits L))) (listBitEncoding (entryUBits L)) :=
  let XB := prodBitEncoding PL (listBitEncoding (entryUBits L))
  let IB := prodBitEncoding NB XB
  let es : Program (List (ℕ × ℕ) × List (EntryU (recPres L).K)) (List (EntryU (recPres L).K)) XB
    (listBitEncoding (entryUBits L)) := projectSecond PL _
  let t : Program (ℕ × (List (ℕ × ℕ) × List (EntryU (recPres L).K))) ℕ IB NB := projectFirst NB XB
  let x : Program (ℕ × (List (ℕ × ℕ) × List (EntryU (recPres L).K))) (List (ℕ × ℕ) × List (EntryU (recPres L).K))
    IB XB := projectSecond NB XB
  let ℓ := (projectFirst PL (listBitEncoding (entryUBits L))).comp x
  let esI := (projectSecond PL (listBitEncoding (entryUBits L))).comp x
  let chunks := (mapFramedList chunkP).comp esI
  let off := (lengthFramedList PB).comp ((flattenFramedList PB).comp ((takeFramedList PL).comp (t.fanout chunks)))
  let e := (getAt (entryUBits L) (joinEntryU [])).comp (t.fanout esI)
  mapOver ((rangeLen (entryUBits L)).comp es) ((relabelEntryAtProgram Wa F eι Γ₀).comp (ℓ.fanout (off.fanout e)))

/-- **The program of the entries of the fold of a label computes them** (Section 15). -/
theorem relabelProgramAt_run (ℓ : List (ℕ × ℕ)) (es : List (EntryU L.K)) :
    (relabelProgramAt Wa F eι Γ₀).run (ℓ, es) = relabelEntriesAt Wa F eι Γ₀ ℓ 0 es := by
  rw [relabelEntriesAt_eq_range ℓ (joinEntryU []) 0 es]
  simp only [relabelProgramAt, mapOver_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, rangeLen_run, mapFramedList_run, takeFramedList_run, flattenFramedList_run,
    lengthFramedList_run, selectFramedListGetD_run, Nat.zero_add]
  refine List.map_congr_left fun t _ => ?_
  rw [← List.map_take]
  exact relabelEntryAtProgram_run Wa F eι Γ₀ ℓ _ _

end Program

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
