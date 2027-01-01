module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkTabs
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.FramedOptionCompact
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# The reader layers as programs

See Section 12. A layer of
readers is read letter by letter: each letter with its variable and its letter of the input (`selTrips`). The layer
reads when every variable is a slot of its reader (`pairOk`); its column is then the tensor fold of the reader leaves
over the identity leaf of the empty word (`selCol_trips`), its slots the slots of its letters (`selLetters_trips`),
and its output its slots followed by the rest of its input (`outSel_readsOn`, with the labels of reader layers). As
programs: the letters by two zips (`selTripsProgram`), the test by a conjunction (`okProgram`), the column by a capped fold from
the last letter (`selColProgram`, exact on every layer by `selColProgram_run`), the output by a compaction (`selOutProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (readsOn)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Complexity.TM2ThreadedListFold

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The letters of a layer -/

section Trips

variable {d : ℕ}

variable (R d) in
/-- A letter of a reader layer with its variable and its letter of the input. -/
abbrev Trip := (Fin R.letters × Option (Fin d)) × SelWord R

/-- **The letters of a reader layer** with their variables and their letters of the input. -/
def selTrips : List (Fin R.letters) → List (Fin d) → SelWord R → List (Trip R d)
  | [], _, _ => []
  | a :: w, ys, su => ((a, ys.head?), su.take 1) :: selTrips w ys.tail (su.drop 1)

/-- Whether the variable of a letter is a slot of its reader. -/
def pairOk (p : Fin R.letters × Option (Fin d)) : Bool :=
  match p.2 with
  | some t => decide (t.val < R.readerCount p.1)
  | none => false

/-- The slot of a letter at its variable. -/
def pairSlot (p : Fin R.letters × Option (Fin d)) : Option (Slot R) :=
  match p.2 with
  | some t => if ht : t.val < R.readerCount p.1 then some ⟨p.1, ⟨t.val, ht⟩⟩ else none
  | none => none

/-- Every triple of a reader layer has an input part of length at most one. -/
theorem selTrips_snd : ∀ (ls : List (Fin R.letters)) (ys : List (Fin d)) (su : SelWord R),
    ∀ x ∈ selTrips ls ys su, x.2.length ≤ 1
  | [], _, _, _, hx => by simp [selTrips] at hx
  | _ :: w, ys, su, x, hx => by
      simp only [selTrips, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp
      · exact selTrips_snd w ys.tail (su.drop 1) x hx

/-- **The slots of a layer are the slots of its letters**, when every letter reads. -/
theorem selLetters_trips : ∀ (ls : List (Fin R.letters)) (ys : List (Fin d)) (su : SelWord R),
    selLetters ls ys = if (selTrips ls ys su).all (fun x => pairOk x.1) then
      some ((selTrips ls ys su).filterMap fun x => pairSlot x.1) else none
  | [], _, _ => rfl
  | _ :: _, [], _ => by simp [selLetters, selTrips, pairOk]
  | a :: w, t :: ys, su => by
      have ih := selLetters_trips w ys (su.drop 1)
      simp only [selLetters, selTrips, List.head?_cons, List.tail_cons, List.all_cons, List.filterMap_cons]
      rw [ih]
      by_cases ht : t.val < R.readerCount a
      · have h1 : pairOk ((a, some t) : Fin R.letters × Option (Fin d)) = true := by simp [pairOk, ht]
        have h2 : pairSlot ((a, some t) : Fin R.letters × Option (Fin d)) = some ⟨a, ⟨t.val, ht⟩⟩ := by
          simp [pairSlot, ht]
        simp only [ht, ↓reduceDIte, h1, h2, Bool.true_and]
        cases (selTrips w ys (su.drop 1)).all (fun x => pairOk x.1) <;> simp
      · have h1 : pairOk ((a, some t) : Fin R.letters × Option (Fin d)) = false := by simp [pairOk, ht]
        simp [ht, h1]

variable (T : EvenTables M hsize Λ val)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)

/-- The column of the letters of a layer: the tensor fold of their reader leaves over the identity leaf of the empty
word. -/
def selColF (h : R.Perms) (xs : List (Trip R d)) : Fin M.blocks → T.Entry :=
  xs.foldr (fun x col => tensCol T (rdVal T leaf (x.1.1.val, x.1.2, h, x.2)).1 col) (ieVal T leaf h)

/-- **The column of a reader layer is the fold of its letters**, when its input has at most one letter for each of
its letters. -/
theorem selCol_trips (h : R.Perms) : ∀ (ls : List (Fin R.letters)) (ys : List (Fin d)) (su : SelWord R),
    su.length ≤ ls.length →
    selCol T leaf h ls ys su = if (selTrips ls ys su).all (fun x => pairOk x.1) then
      some (selColF T leaf h (selTrips ls ys su)) else none
  | [], ys, su, hsu => by
      have : su = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_nil] at hsu; omega)
      subst this
      rfl
  | _ :: _, [], _, _ => by simp [selCol, selTrips, pairOk]
  | a :: w, t :: ys, su, hsu => by
      have ih := selCol_trips h w ys (su.drop 1)
        (by rw [List.length_drop]; simp only [List.length_cons] at hsu; omega)
      simp only [selCol, selTrips, List.head?_cons, List.tail_cons, List.all_cons]
      rw [ih]
      by_cases ht : t.val < R.readerCount a
      · have h1 : pairOk ((a, some t) : Fin R.letters × Option (Fin d)) = true := by simp [pairOk, ht]
        simp only [ht, ↓reduceDIte, h1, Bool.true_and]
        cases hc : (selTrips w ys (su.drop 1)).all (fun x => pairOk x.1)
        · simp
        · simp only [↓reduceIte, Option.map_some, Option.some.injEq]
          funext c
          simp only [selColF, List.foldr_cons, tensCol, rdVal, a.isLt, ↓reduceDIte, Fin.eta, ht]
      · have h1 : pairOk ((a, some t) : Fin R.letters × Option (Fin d)) = false := by simp [pairOk, ht]
        simp [ht, h1]

end Trips

/-! ## The programs -/

section Programs

variable {d : ℕ}

variable (R d) in
/-- The encoding of a letter with its variable. -/
abbrev pairBits : BitEncoding (Fin R.letters × Option (Fin d)) :=
  prodBitEncoding (finBitEncoding R.letters) (optionBitEncoding (finBitEncoding d))

variable (R d) in
/-- The encoding of a letter with its variable and its letter of the input. -/
abbrev tripBits : BitEncoding (Trip R d) := prodBitEncoding (pairBits R d) swBits

variable (R d) in
/-- The encoding of a layer with its variables and its input. -/
abbrev layerBits : BitEncoding (List (Fin R.letters) × (List (Fin d) × SelWord R)) :=
  prodBitEncoding (listBitEncoding (finBitEncoding R.letters)) (prodBitEncoding (listBitEncoding (finBitEncoding d))
    swBits)

/-- Pairs of a list with the entries of another at the same index, a default past its end. -/
def zipD {α β : Type} (dflt : β) : List α → List β → List (α × β)
  | [], _ => []
  | a :: l, l' => (a, l'.head?.getD dflt) :: zipD dflt l l'.tail

/-- Mapping with the index into the second list with a default is `zipD`. -/
theorem zipD_eq {α β : Type} (dflt : β) : ∀ (l : List α) (l' : List β),
    l.mapIdx (fun i a => (a, l'[i]?.getD dflt)) = zipD dflt l l'
  | [], _ => rfl
  | a :: l, l' => by
      rw [List.mapIdx_cons, zipD, ← zipD_eq dflt l l'.tail]
      congr 1
      · cases l' <;> rfl
      · congr 1
        funext i b
        cases l' <;> simp

/-- The triples of a reader layer are the two-step `zipD` of the letters, the tuple and the input slots. -/
theorem selTrips_zipD : ∀ (ls : List (Fin R.letters)) (ys : List (Fin d)) (su : SelWord R),
    zipD [] (zipD none ls (ys.map some)) (su.map fun s => [s]) = selTrips ls ys su
  | [], _, _ => rfl
  | a :: w, ys, su => by
      rw [zipD, zipD, selTrips, ← selTrips_zipD w ys.tail (su.drop 1)]
      congr 1
      · cases ys <;> cases su <;> rfl
      · simp only [List.map_tail, List.drop_one]

/-- **The letters of a layer as a program.** -/
def selTripsProgram : Program (List (Fin R.letters) × (List (Fin d) × SelWord R)) (List (Trip R d)) (layerBits R d)
    (listBitEncoding (tripBits R d)) :=
  let X := layerBits R d
  let ls : Program _ (List (Fin R.letters)) X _ := projectFirst _ _
  let ys : Program _ (List (Option (Fin d))) X (listBitEncoding (optionBitEncoding (finBitEncoding d))) :=
    (mapFramedList (optionSome (finBitEncoding d))).comp ((projectFirst _ _).comp (projectSecond _ _))
  let sus : Program _ (List (SelWord R)) X (listBitEncoding swBits) :=
    (mapFramedList (singletonFramedList slotBits)).comp ((projectSecond _ _).comp (projectSecond _ _))
  let pairs : Program _ (List (Fin R.letters × Option (Fin d))) X (listBitEncoding (pairBits R d)) :=
    (zipFramedListsWithDefault (finBitEncoding R.letters) (optionBitEncoding (finBitEncoding d)) none).comp
      (ls.fanout ys)
  (zipFramedListsWithDefault (pairBits R d) swBits []).comp (pairs.fanout sus)

/-- The program of the triples returns `selTrips`. -/
@[simp] theorem selTripsProgram_run (ls : List (Fin R.letters)) (ys : List (Fin d)) (su : SelWord R) :
    (selTripsProgram (R := R) (d := d)).run (ls, (ys, su)) = selTrips ls ys su := by
  simp only [selTripsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    zipFramedListsWithDefault_run, mapFramedList_run]
  rw [zipD_eq, zipD_eq]
  exact selTrips_zipD ls ys su

/-- Whether every letter of a list reads, as a program. -/
def okProgram : Program (List (Trip R d)) Bool (listBitEncoding (tripBits R d)) BB :=
  allBoolFramedListProgram.comp (mapFramedList ((ofFiniteDomain (pairBits R d) BB pairOk).comp (projectFirst _ _)))

/-- Folding conjunction over a list from `b` is `b` and all entries. -/
theorem foldl_band (l : List Bool) : ∀ b : Bool, l.foldl (fun a v => a && v) b = (b && l.all id) := by
  induction l with
  | nil => intro b; simp
  | cons v l ih => intro b; rw [List.foldl_cons, ih]; simp [Bool.and_assoc]

/-- The program of the order test returns whether every triple is in order. -/
@[simp] theorem okProgram_run (xs : List (Trip R d)) : (okProgram (R := R) (d := d)).run xs = xs.all fun x => pairOk x.1 := by
  simp only [okProgram, Program.comp_run, allBoolFramedListProgram_run, mapFramedList_run]
  rw [foldl_band]
  simp only [Bool.true_and, List.all_map]
  rfl

open Classical in
/-- The slots of the letters of a list, as a program. -/
def slotsP : Program (List (Trip R d)) (SelWord R) (listBitEncoding (tripBits R d)) swBits :=
  if hS : Nonempty (Slot R) then
    (compactOptionFramedList slotBits (Classical.choice hS)).comp
      (mapFramedList ((ofFiniteDomain (pairBits R d) (optionBitEncoding slotBits) pairSlot).comp (projectFirst _ _)))
  else constant _ _ []

/-- The program of the slots returns the slots of the triples. -/
@[simp] theorem slotsProgram_run (xs : List (Trip R d)) :
    (slotsP (R := R) (d := d)).run xs = xs.filterMap fun x => pairSlot x.1 := by
  unfold slotsP
  split_ifs with hS
  · simp [List.filterMap_map, Function.comp_def]
  · simp only [constant_run]
    symm
    rw [List.filterMap_eq_nil_iff]
    intro x _
    rcases e : pairSlot x.1 with _ | s
    · rfl
    · exact absurd ⟨s⟩ hS

/-- **The output of a layer at the rest of its input**: its slots and the rest when every letter reads, the empty
word otherwise. -/
def selOutF (ls : List (Fin R.letters)) (ys : List (Fin d)) (rest : SelWord R) : SelWord R :=
  match selLetters ls ys with
  | some sl => sl ++ rest
  | none => []

/-- The output of a layer as a program. -/
def selOutProgram : Program ((List (Fin R.letters) × List (Fin d)) × SelWord R) (SelWord R)
    (prodBitEncoding (prodBitEncoding (listBitEncoding (finBitEncoding R.letters)) (listBitEncoding (finBitEncoding d)))
      swBits) swBits :=
  let X := prodBitEncoding (prodBitEncoding (listBitEncoding (finBitEncoding R.letters))
    (listBitEncoding (finBitEncoding d))) swBits
  let trips : Program _ (List (Trip R d)) X (listBitEncoding (tripBits R d)) :=
    (selTripsProgram (R := R) (d := d)).comp (((projectFirst _ _).comp (projectFirst _ _)).fanout
      (((projectSecond _ _).comp (projectFirst _ _)).fanout (constant _ swBits [])))
  ifProgram ((okProgram (R := R) (d := d)).comp trips) (appP ((slotsP (R := R) (d := d)).comp trips) (projectSecond _ _))
    (constant _ _ [])

/-- The program of the output of a reader layer returns `selOutF`. -/
@[simp] theorem selOutProgram_run (ls : List (Fin R.letters)) (ys : List (Fin d)) (rest : SelWord R) :
    (selOutProgram (R := R) (d := d)).run ((ls, ys), rest) = selOutF ls ys rest := by
  simp only [selOutProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, selTripsProgram_run, okProgram_run, appP_run, slotsProgram_run, selOutF]
  rw [selLetters_trips ls ys []]
  split_ifs <;> rfl

/-! ### The column of a layer -/

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)

/-- The state of the fold of a layer: the twist and the column. -/
abbrev SCState := R.Perms × (Fin M.blocks → T.Entry)

/-- The encoding of the state of the fold of a layer. -/
abbrev scStateBits : BitEncoding (SCState T) := prodBitEncoding permsBits (colBits T LB)

/-- **One step of the fold of a layer**: the reader leaf of a letter tensored with the column so far. -/
def scStepProgram : Program (SCState T × Trip R d) (SCState T) (prodBitEncoding (scStateBits T LB) (tripBits R d))
    (scStateBits T LB) :=
  let X := prodBitEncoding (scStateBits T LB) (tripBits R d)
  let hP : Program _ R.Perms X permsBits := (projectFirst _ _).comp (projectFirst _ _)
  let colP : Program _ (Fin M.blocks → T.Entry) X (colBits T LB) := (projectSecond _ _).comp (projectFirst _ _)
  let xP : Program _ (Trip R d) X (tripBits R d) := projectSecond _ _
  let aP : Program _ ℕ X NB :=
    (ofFiniteDomain (finBitEncoding R.letters) NB Fin.val).comp ((projectFirst _ _).comp ((projectFirst _ _).comp xP))
  let tP : Program _ (Option (Fin d)) X (optionBitEncoding (finBitEncoding d)) :=
    (projectSecond _ _).comp ((projectFirst _ _).comp xP)
  let sP : Program _ (SelWord R) X swBits := (projectSecond _ _).comp xP
  let leafC : Program _ (Fin M.blocks → T.Entry) X (colBits T LB) :=
    (projectFirst _ _).comp ((rdTabProgram T LB leaf).comp (aP.fanout (tP.fanout (hP.fanout sP))))
  hP.fanout ((tensColProgram T LB).comp (leafC.fanout colP))

/-- One step of the selection column program tensors the reader column of the triple with the column. -/
@[simp] theorem scStepProgram_run (h : R.Perms) (col : Fin M.blocks → T.Entry) (x : Trip R d) :
    (scStepProgram T LB leaf).run ((h, col), x) =
      (h, tensCol T ((rdTabProgram T LB leaf).run (x.1.1.val, x.1.2, h, x.2)).1 col) := by
  simp [scStepProgram]

/-- The weight bound of the leaves of the fold: the reader leaves, the identity leaves of the empty word and the
tensor table. -/
def selW : ℕ :=
  ((oneKeys (d := d) R.letters 1).map fun k => cw T LB (rdVal T leaf k).1).sum +
    (MemoKey.permsList.map fun h => cw T LB (ieVal T leaf h)).sum + tensW T LB

/-- Every column of the reader table has weight at most `selW`. -/
theorem cw_rdTabP (k : ℕ × Option (Fin d) × R.Perms × SelWord R) :
    cw T LB ((rdTabProgram T LB leaf).run k).1 ≤ selW (d := d) T LB leaf := by
  unfold selW
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_right _ _)
  rw [rdTabProgram, fixedFiniteValueTableProgram_run]
  rcases hget : ((oneKeys (d := d) R.letters 1).map (rdVal T leaf))[(oneKeys (d := d) R.letters 1).idxOf k]? with
    _ | v
  · simp [cw_noneCol]
  · simp only [Option.getD_some]
    obtain ⟨k', hk', rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hget)
    exact List.single_le_sum (l := (oneKeys (d := d) R.letters 1).map fun k => cw T LB (rdVal T leaf k).1)
      (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨k', hk', rfl⟩)

/-- The identity column has weight at most `selW`. -/
theorem cw_ieVal (h : R.Perms) : cw T LB (ieVal T leaf h) ≤ selW (d := d) T LB leaf := by
  unfold selW
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  exact List.single_le_sum (l := MemoKey.permsList.map fun h => cw T LB (ieVal T leaf h))
    (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨h, mem_permsList h, rfl⟩)

/-- The tensor weight is at most `selW`. -/
theorem tensW_le_selW : tensW T LB ≤ selW (d := d) T LB leaf := by
  unfold selW
  omega

/-- The column after some steps of the fold has weight at most the bound of the leaves and two per step. -/
theorem cw_scFold (h : R.Perms) : ∀ (xs : List (Trip R d)) (col : Fin M.blocks → T.Entry) (m : ℕ),
    cw T LB col ≤ selW (d := d) T LB leaf + 2 * m →
      cw T LB (xs.foldl (fun c x => tensCol T ((rdTabProgram T LB leaf).run (x.1.1.val, x.1.2, h, x.2)).1 c) col) ≤
        selW (d := d) T LB leaf + 2 * (m + xs.length)
  | [], col, m, hc => by simpa using hc
  | x :: xs, col, m, hc => by
      rw [List.foldl_cons, List.length_cons, show m + (xs.length + 1) = m + 1 + xs.length by omega]
      refine cw_scFold h xs _ (m + 1) ?_
      have h1 := cw_tensCol T LB ((rdTabProgram T LB leaf).run (x.1.1.val, x.1.2, h, x.2)).1 col
      have h2 := cw_rdTabP T LB leaf (x.1.1.val, x.1.2, h, x.2)
      have h3 := tensW_le_selW (d := d) T LB leaf
      omega

/-- **The column of a layer as a program**: a capped fold from the last letter. -/
def selColProgram : Program (R.Perms × List (Trip R d)) (Fin M.blocks → T.Entry)
    (prodBitEncoding permsBits (listBitEncoding (tripBits R d))) (colBits T LB) :=
  let X := prodBitEncoding permsBits (listBitEncoding (tripBits R d))
  let init : Program _ (SCState T) X (scStateBits T LB) :=
    (projectFirst _ _).fanout ((ieTabProgram T LB leaf).comp (projectFirst _ _))
  let rev : Program _ (List (Trip R d)) X (listBitEncoding (tripBits R d)) :=
    (reverseFramedList _).comp (projectSecond _ _)
  (projectSecond _ _).comp ((boundedFold (scStateBits T LB) (tripBits R d) (scStepProgram T LB leaf) (1, noneCol T)
    (idCap T LB (selW (d := d) T LB leaf)) 2).comp (init.fanout rev))

/-- Folding the step of the selection column keeps the twist and folds the tensor with the reader columns. -/
theorem scStep_foldl (h : R.Perms) : ∀ (ys : List (Trip R d)) (col : Fin M.blocks → T.Entry),
    ys.foldl (fun s x => (scStepProgram T LB leaf).run (s, x)) (h, col) =
      (h, ys.foldl (fun c x => tensCol T ((rdTabProgram T LB leaf).run (x.1.1.val, x.1.2, h, x.2)).1 c) col)
  | [], _ => rfl
  | x :: ys, col => by rw [List.foldl_cons, scStepProgram_run, scStep_foldl h ys, List.foldl_cons]

/-- The right fold of the reader columns of triples with short input parts over the identity column is the selection
column. -/
theorem foldr_rd_eq (h : R.Perms) : ∀ (xs : List (Trip R d)), (∀ x ∈ xs, x.2.length ≤ 1) →
    xs.foldr (fun x c => tensCol T ((rdTabProgram T LB leaf).run (x.1.1.val, x.1.2, h, x.2)).1 c) (ieVal T leaf h) =
      selColF T leaf h xs
  | [], _ => rfl
  | x :: xs, hx => by
      have ih := foldr_rd_eq h xs (fun y hy => hx y (List.mem_cons_of_mem x hy))
      rw [List.foldr_cons, rdTabProgram_run T LB leaf _ _ _ _ (hx x List.mem_cons_self), ih]
      rfl

/-- The states of the fold of a layer fit the cap. -/
theorem scFold_bound (h : R.Perms) (xs : List (Trip R d)) (consumed remaining : List (Trip R d))
    (hsplit : xs.reverse = consumed ++ remaining) :
    (scStateBits T LB).size (h, consumed.foldl
        (fun c x => tensCol T ((rdTabProgram T LB leaf).run (x.1.1.val, x.1.2, h, x.2)).1 c) (ieVal T leaf h)) ≤
      idCap T LB (selW (d := d) T LB leaf) *
        ((prodBitEncoding (scStateBits T LB) (listBitEncoding (tripBits R d))).size ((h, ieVal T leaf h),
          xs.reverse) + 1) ^ 2 := by
  set W0 := selW (d := d) T LB leaf
  set n := (prodBitEncoding (scStateBits T LB) (listBitEncoding (tripBits R d))).size ((h, ieVal T leaf h),
    xs.reverse) with hn
  have en : n = 2 * (2 * (permsBits (R := R)).size h + 1 + (colBits T LB).size (ieVal T leaf h)) + 1 +
      (listBitEncoding (tripBits R d)).size xs.reverse := by
    simp only [hn, prodBitEncoding_size]
  have hlen : consumed.length ≤ n := by
    have h1 := congrArg List.length hsplit
    simp only [List.length_append] at h1
    have h2 := length_le_listBitEncodingSize (tripBits R d) xs.reverse
    omega
  have hw := cw_scFold T LB leaf h consumed (ieVal T leaf h) 0
    (by have := cw_ieVal (d := d) T LB leaf h; omega)
  generalize consumed.foldl (fun c x => tensCol T ((rdTabProgram T LB leaf).run (x.1.1.val, x.1.2, h, x.2)).1 c)
    (ieVal T leaf h) = col at hw ⊢
  have hcol := col_size_le T LB col
  have hmono : 2 * (LB.sizeK * (cw T LB col + 1)) + finK T + 4 ≤
      2 * (LB.sizeK * (W0 + 2 * n + 1)) + finK T + 4 := by
    have : LB.sizeK * (cw T LB col + 1) ≤ LB.sizeK * (W0 + 2 * n + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hmono2 := Nat.mul_le_mul_left M.blocks hmono
  have esz : (scStateBits T LB).size (h, col) = 2 * (permsBits (R := R)).size h + 1 + (colBits T LB).size col := by
    simp only [prodBitEncoding_size]
  rw [esz]
  unfold idCap
  have hW0 : W0 ≤ W0 * (n + 3) := Nat.le_mul_of_pos_right _ (by omega)
  exact idCap_arith (len := 1) (W := W0 + 2 * n) (by omega) (by omega) (by omega) (by omega)

/-- **The column of a layer as a program is the fold of its letters** on every list of letters with at most one
input letter each. -/
theorem selColProgram_run (h : R.Perms) (xs : List (Trip R d)) (hxs : ∀ x ∈ xs, x.2.length ≤ 1) :
    (selColProgram T LB leaf).run (h, xs) = selColF T leaf h xs := by
  have e1 : (selColProgram T LB leaf).run (h, xs) = ((boundedFold (scStateBits T LB) (tripBits R d) (scStepProgram T LB leaf)
      (1, noneCol T) (idCap T LB (selW (d := d) T LB leaf)) 2).run ((h, ieVal T leaf h), xs.reverse)).2 := by
    simp [selColProgram, reverseFramedList_run]
  rw [e1, boundedFold_run, scStep_foldl, List.foldl_reverse]
  · exact foldr_rd_eq T LB leaf h xs hxs
  · intro consumed remaining hsplit
    rw [stateAfter, scStep_foldl]
    exact scFold_bound T LB leaf h xs consumed remaining hsplit

end Programs

end SymPlGH.Evaluation.Odd.Record.EvenProg
