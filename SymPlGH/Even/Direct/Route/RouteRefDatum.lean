module

public import SymPlGH.Even.Direct.Route.RouteFrameAt
public import SymPlGH.Even.Direct.Route.RouteField
public import SymPlGH.Even.Direct.Route.RouteNamesAlgebraic
public import SymPlGH.Even.Direct.KeyNameIdentified
public import SymPlGH.Even.Direct.Route.RouteRailNatural
public import SymPlGH.Evaluation.Odd.Record.LetterLinesConj

/-!
# The datum of the typed names in reference letter coordinates

Lemma 13.23 (the carriers and readers of the names, the reader ranges as sums of matrix bimodules), Lemma 14.37
(coordinates in one fixed number field `FF`, closed under conjugation and containing every fixed constant), Section 13
and Lemma 14.24.

The labelled names of the route read the table in the coordinates of its letters: a key is moved from the chart of its
packet to the coordinates of its letter by the change `Jᴴ K` (`letterChange`). The names are defined here over any
letters `E` of the table (`keyLabelledNameAt`, `labelledNameAt`, on the names `tableNames` of dimensions `tableDimAt E`
read by the codes `tableNameSort`); the route's are those at its letters. Two choices of letters differ on each key by
the unitary `J_kᴴ J⁰_k` between their coordinates, and the names, the typed datum and its letter lines move along it.

A reference choice of letters is made before the letters of the route (`routeRefLetters`, over the field of the datum):
the datum of the typed names in its coordinates (`routeRefTD`, without coupons) has matrix units of its reference
(`routeRefUnits`) and letter lines (`routeRefLines`) with algebraic entries. These entries and the reference coordinates
are numbers fixed before the letters (`routeRefValues`), so the field of the letters of the route contains them, and
the letter lines of the datum of the route, the reference lines moved by `J_kᴴ J⁰_k`, lie in it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open SymPlGH.FieldEntries (algebraicSubfield mem_algebraicSubfield starClosed_algebraicSubfield)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The entrance codes of the route** (for Lemma 14.32): their local family is the family of the route. -/
abbrev routeCodes : CodeFamily EntranceCode :=
  carrierCodes D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite

/-! ## The labelled names of the keys -/

/-- **The permutation of the variants by the letter of a key** (for Lemma 14.32): the permutation of the carry at
the carry of a tag, one at every other key. -/
def routeKeyPerm : EntranceTableKey D period phasePeriod DL DR → Equiv.Perm (ClassVariant D DL DR C)
  | .inl (.inl tag) => carryVariantPerm D DL DR C X.fixed X.finite tag
  | _ => 1

variable (C) in
/-- **The code reading the letter of a key** (for Lemma 14.32): the variant of the start of its tag
at a carry, the pointed code of its bank at a current, a pad or a field current. -/
def routeKeySort : EntranceTableKey D period phasePeriod DL DR → VariantCode D DL DR C
  | .inl (.inl tag) => .inl (sourceVariant D DL DR C tag.start)
  | .inl (.inr (.inl _)) => .inr false
  | .inl (.inr (.inr _)) => .inr true
  | .inr (.inl (b, _, _)) => .inr b
  | .inr (.inr (.inl _)) => .inr false
  | .inr (.inr (.inr _)) => .inr true

/-- **The letter of a key permutes the variants by the permutation of the key** (for Lemma 14.32). -/
theorem tablePerm_index_routeKey (k : EntranceTableKey D period phasePeriod DL DR) :
    tablePerm D DL DR C X.fixed X.finite (tableLetterIndex D DL DR k, false) = routeKeyPerm X k := by
  rcases k with (tag | x | y) | k'
  · exact tablePerm_index_tag D DL DR C X.fixed X.finite tag
  all_goals exact tablePerm_index_of_ne_tag D DL DR C X.fixed X.finite _ (by intro _ h; cases h) false

variable (E : EvenTableLetters D DL DR C)

/-- **The labelled name of a key in the coordinates of its letter in the letters `E`** (Lemmas 13.23 and 14.24): the
carrier `W` of a tag read by the variant of the start of the tag with the permutation of its carry; a current, a pad
or a field current read by the atoms of the pointed code of its bank at its root, with the permutation one; each moved
to the coordinates of the letter of the key. -/
def keyLabelledNameAt : (k : EntranceTableKey D period phasePeriod DL DR) →
    LabelledName (R := ClassVariant D DL DR C) (routeCodes X) (E.dim (tableLetterIndex D DL DR k))
      (routeKeyPerm X k) (routeKeySort C k)
  | .inl (.inl tag) =>
      carrierLabelledName D DL DR C X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right X.conjK X.keep
        X.finite tag (anchor_of_column (opposite := X.opposite) X.colR)
        (anchor_of_column (opposite := X.opposite) X.colL) (tableProbeR D DL DR C X.fixed (nativeSourceOne C.large))
        X.colR X.colL (letterChange E (.inl (.inl tag))) (letterChange_iso E _) (letterChange_coiso E _)
  | .inl (.inr (.inl x)) =>
      leftBankLabelledName D DL DR C X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right X.conjK X.keep
        X.finite x (Equiv.refl _) DL.root (localProbeL_vacuum D DL DR C X.ex X.opposite X.fixes X.probes X.fixed)
        (localFlipsL D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite
          X.colL) (letterChange E (.inl (.inr (.inl x)))) (letterChange_iso E _) (letterChange_coiso E _)
  | .inl (.inr (.inr y)) =>
      rightBankLabelledName D DL DR C X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right X.conjK
        X.keep X.finite y (Equiv.refl _) DR.root (localProbeR_vacuum D DL DR C X.ex X.opposite X.fixes X.probes X.fixed)
        (localFlipsR D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite
          X.colR) (letterChange E (.inl (.inr (.inr y)))) (letterChange_iso E _) (letterChange_coiso E _)
  | .inr (.inl (false, a, b)) =>
      leftBankLabelledName D DL DR C X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right X.conjK X.keep
        X.finite DL.identityBankLabel (Equiv.refl _) DL.root
        (localProbeL_vacuum D DL DR C X.ex X.opposite X.fixes X.probes X.fixed)
        (localFlipsL D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite
          X.colL) (letterChange E (.inr (.inl (false, a, b)))) (letterChange_iso E _) (letterChange_coiso E _)
  | .inr (.inl (true, a, b)) =>
      rightBankLabelledName D DL DR C X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right X.conjK
        X.keep X.finite DR.identityBankLabel (Equiv.refl _) DR.root
        (localProbeR_vacuum D DL DR C X.ex X.opposite X.fixes X.probes X.fixed)
        (localFlipsR D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite
          X.colR) (letterChange E (.inr (.inl (true, a, b)))) (letterChange_iso E _) (letterChange_coiso E _)
  | .inr (.inr (.inl (x, u))) =>
      leftBankLabelledName D DL DR C X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right X.conjK X.keep
        X.finite x (Equiv.refl _) DL.root (localProbeL_vacuum D DL DR C X.ex X.opposite X.fixes X.probes X.fixed)
        (localFlipsL D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite
          X.colL) (letterChange E (.inr (.inr (.inl (x, u))))) (letterChange_iso E _) (letterChange_coiso E _)
  | .inr (.inr (.inr (y, u))) =>
      rightBankLabelledName D DL DR C X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right X.conjK
        X.keep X.finite y (Equiv.refl _) DR.root (localProbeR_vacuum D DL DR C X.ex X.opposite X.fixes X.probes X.fixed)
        (localFlipsR D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite
          X.colR) (letterChange E (.inr (.inr (.inr (y, u))))) (letterChange_iso E _) (letterChange_coiso E _)

/-! ## The names of the table -/

/-- **The names of the table** (for Lemma 14.32): the old letters (the numbers of the keys), the two strands and the
host; the same for all letters of the table. -/
def tableNames (DL : NativeBankShoreData L) (_C : D.RightEntranceCarriers DR.control period phasePeriod) : List ℕ :=
  List.range (Fintype.card (EntranceTableKey D period phasePeriod DL DR)) ++
    [Fintype.card (EntranceTableKey D period phasePeriod DL DR),
      Fintype.card (EntranceTableKey D period phasePeriod DL DR) + 1,
      Fintype.card (EntranceTableKey D period phasePeriod DL DR) + 2]

omit [Nonempty (Fin q)] [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)] in
/-- There are table names. -/
theorem tableNames_pos : 0 < (tableNames DL C).length := by
  simp [tableNames]

omit [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)] in
/-- The table names are the old letters followed by the three physical letters. -/
theorem tableNames_eq : tableNames DL C = E.oldLetters ++ [E.letterCount, E.letterCount + 1, E.letterCount + 2] :=
  rfl

/-- **The dimensions of the table of the letters `E`** (Theorem 14.1): `q` at the strands and the
host, the dimension of the
letter elsewhere. -/
def tableDimAt (n : ℕ) : ℕ :=
  if n = E.letterCount ∨ n = E.letterCount + 1 ∨ n = E.letterCount + 2 then q else E.dim n

omit [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)] in
/-- The dimension of the table letter of an old name is its table dimension. -/
theorem tableDimAt_key {n : ℕ} (h : n ∈ E.oldLetters) :
    E.dim (tableLetterIndex D DL DR (E.keyOf n)) = tableDimAt E n := by
  have hlt : n < E.letterCount := List.mem_range.mp h
  have hne : ¬(n = E.letterCount ∨ n = E.letterCount + 1 ∨ n = E.letterCount + 2) := by omega
  rw [tableDimAt, ite_eq_right hne, E.index_keyOf h]

omit [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)] in
/-- A table name that is not old has dimension `q`. -/
theorem tableDimAt_not_old {n : ℕ} (hn : n ∈ tableNames DL C) (h : n ∉ E.oldLetters) :
    tableDimAt E n = q := by
  rw [tableNames_eq E] at hn
  rcases List.mem_append.mp hn with hold | hphys
  · exact absurd hold h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hphys
    rw [tableDimAt, ite_eq_left (by omega)]

variable (DL C) in
/-- **The code reading a name of the table** (Lemmas 13.23 and 14.24): at an old letter the code reading the letter
of its key, the pointed code of the shore R at the strand `A_R`, that of the shore L at `A_L` and the host. -/
def tableNameSort (n : ℕ) : VariantCode D DL DR C :=
  if n ∈ List.range (Fintype.card (EntranceTableKey D period phasePeriod DL DR)) then
    routeKeySort C (keyAt (tableLetterIndex D DL DR) (defaultKey D DL DR C) n)
  else if n = Fintype.card (EntranceTableKey D period phasePeriod DL DR) + 1 then .inr true else .inr false

omit [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)] in
/-- The sort of an old table name is the sort of its key. -/
theorem tableNameSort_old {n : ℕ} (h : n ∈ E.oldLetters) : tableNameSort DL C n = routeKeySort C (E.keyOf n) := by
  have h' : n ∈ List.range (Fintype.card (EntranceTableKey D period phasePeriod DL DR)) := h
  unfold tableNameSort
  rw [ite_eq_left h']
  rfl

omit [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)] in
/-- The right strand name has the right rail sort. -/
theorem tableNameSort_strandR {n : ℕ} (h : n ∉ E.oldLetters) (hR : n = E.letterCount + 1) :
    tableNameSort DL C n = .inr true := by
  have h' : n ∉ List.range (Fintype.card (EntranceTableKey D period phasePeriod DL DR)) := h
  have hR' : n = Fintype.card (EntranceTableKey D period phasePeriod DL DR) + 1 := hR
  unfold tableNameSort
  rw [ite_eq_right h', ite_eq_left hR']

omit [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)] in
/-- The left strand and host names have the left rail sort. -/
theorem tableNameSort_strandL {n : ℕ} (h : n ∉ E.oldLetters) (hR : n ≠ E.letterCount + 1) :
    tableNameSort DL C n = .inr false := by
  have h' : n ∉ List.range (Fintype.card (EntranceTableKey D period phasePeriod DL DR)) := h
  have hR' : n ≠ Fintype.card (EntranceTableKey D period phasePeriod DL DR) + 1 := hR
  unfold tableNameSort
  rw [ite_eq_right h', ite_eq_right hR']

omit [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)] in
/-- **A letter off the old letters permutes the variants by one** (for Lemma 14.32). -/
theorem tablePerm_of_not_oldAt {n : ℕ} (h : n ∉ E.oldLetters) (o : Bool) :
    tablePerm D DL DR C X.fixed X.finite (n, o) = 1 :=
  tablePerm_of_not_key D DL DR C X.fixed X.finite (n, o) fun k hk => by
    have hk' : tableLetterIndex D DL DR k = n := hk
    refine h ?_
    rw [← hk']
    exact (E.mem_oldLetters _).mpr ⟨k, rfl⟩

/-- **The labelled names of the table of the letters `E`** (for Lemma 14.32): an old letter
is the labelled name of its key in the coordinates of its letter; the strand `A_R` is the rail of the shore R, and
`A_L` and the host the rail of the shore L (the host read in the chart of `A_L`), at the permutation one; each with the
permutation of its letter in the table and the code reading it. -/
def labelledNameAt (n : ℕ) (hn : n ∈ tableNames DL C) :
    LabelledName (R := ClassVariant D DL DR C) (routeCodes X) (tableDimAt E n)
      (tablePerm D DL DR C X.fixed X.finite (n, false)) (tableNameSort DL C n) :=
  if h : n ∈ E.oldLetters then
    (keyLabelledNameAt X E (E.keyOf n)).cast (tableDimAt_key E h)
      ((tablePerm_index_routeKey X _).symm.trans
        (congrArg (fun m => tablePerm D DL DR C X.fixed X.finite (m, false)) (E.index_keyOf h)))
      (tableNameSort_old E h).symm
  else if hR : n = E.letterCount + 1 then
    (rightRailLabelledName D DL DR C X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right X.conjK X.keep
      X.finite (localFlipsR D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite
        X.colR) (physicalChange (tableDimAt_not_old E hn h)) (physicalChange_iso _)
      (physicalChange_coiso _)).cast rfl (tablePerm_of_not_oldAt X E h false).symm (tableNameSort_strandR E h hR).symm
  else
    (leftRailLabelledName D DL DR C X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right X.conjK X.keep
      X.finite (localFlipsL D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite
        X.colL) (physicalChange (tableDimAt_not_old E hn h)) (physicalChange_iso _)
      (physicalChange_coiso _)).cast rfl (tablePerm_of_not_oldAt X E h false).symm (tableNameSort_strandL E h hR).symm

/-! ## The entries of the labelled names -/

/-- **The labelled name of a key has its entries in a conjugation-closed subfield** (Lemma 13.23 and
Theorem 14.1) when the
letter coordinates of the key, the probe passages and atoms of the pointed codes, and the code passages through the
carriers `W` and the charts of their packets have: they are those of the name of the key (`keyNameCarriers_mem`). -/
theorem keyLabelledNameAt_entriesIn (S : Subfield ℂ) (hS : SymPlGH.FieldEntries.StarClosed S)
    (k : EntranceTableKey D period phasePeriod DL DR) (hJ : ∀ y i, letterJ E k y i ∈ S)
    (hL : ∀ s i j, (localProbeL D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).matrixPassage i j ∈ S)
    (hLa : ∀ a i j, L.split.codeAtom a i j ∈ S)
    (hR : ∀ s i j, (localProbeR D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).matrixPassage i j ∈ S)
    (hRa : ∀ a i j, T.split.codeAtom a i j ∈ S)
    (hW : ∀ tag c i j, (Classical.choose (carrierPass_letterReads D DL DR C tag) c).operator i j ∈ S)
    (hWc : ∀ tag y a, (C.packetAt DL.control tag).val.cut.chart y a ∈ S) :
    (keyLabelledNameAt X E k).EntriesIn S := by
  obtain ⟨h₁, h₂⟩ := keyNameCarriers_mem D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK
    X.keep X.finite X.fixed E X.colR X.colL S hS k hJ hL hLa hR hRa hW hWc
  rcases k with ((tag | x | y) | ⟨_ | _, a, c⟩ | (⟨x, u⟩ | ⟨y, u⟩))
  · refine ⟨fun o s u w => ?_, fun x u w => h₂ false x u w, fun x u w => h₂ true x u w⟩
    rcases o with _ | _
    · exact h₁ false s u w
    · exact h₁ true s u w
  all_goals exact ⟨fun o s u w => h₁ o s u w, fun x u w => h₂ false x u w, fun x u w => h₂ true x u w⟩

/-- **The labelled names of the table have their entries in a conjugation-closed subfield** (for Lemma 14.32) when the
letter coordinates of the table, the probe passages and atoms of the pointed codes, the code passages through the
carriers `W` and the charts of their packets, and the probe passages through the rails do. -/
theorem labelledNameAt_entriesIn (S : Subfield ℂ) (hS : SymPlGH.FieldEntries.StarClosed S)
    (hJ : ∀ k y i, letterJ E k y i ∈ S)
    (hL : ∀ s i j, (localProbeL D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).matrixPassage i j ∈ S)
    (hLa : ∀ a i j, L.split.codeAtom a i j ∈ S)
    (hR : ∀ s i j, (localProbeR D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).matrixPassage i j ∈ S)
    (hRa : ∀ a i j, T.split.codeAtom a i j ∈ S)
    (hW : ∀ tag c i j, (Classical.choose (carrierPass_letterReads D DL DR C tag) c).operator i j ∈ S)
    (hWc : ∀ tag y a, (C.packetAt DL.control tag).val.cut.chart y a ∈ S)
    (hUL : ∀ s i j, (localProbeL D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).passage i j ∈ S)
    (hUR : ∀ s i j, (localProbeR D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).passage i j ∈ S)
    (n : ℕ) (hn : n ∈ tableNames DL C) : (labelledNameAt X E n hn).EntriesIn S := by
  unfold labelledNameAt
  split_ifs with h hR'
  · exact LabelledName.cast_prop _ _ _ _ (fun _ _ _ N => N.EntriesIn S)
      (keyLabelledNameAt_entriesIn X E S hS _ (hJ _) hL hLa hR hRa hW hWc)
  · obtain ⟨h₁, h₂⟩ := railRNameCarriers_mem D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right
      X.conjK X.keep X.finite X.fixed X.colR S hS hUR (tableDimAt_not_old E hn h)
    exact LabelledName.cast_prop _ _ _ _ (fun _ _ _ N => N.EntriesIn S)
      ⟨fun o s u w => h₁ o s u w, fun x u w => h₂ false x u w, fun x u w => h₂ true x u w⟩
  · obtain ⟨h₁, h₂⟩ := railLNameCarriers_mem D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right
      X.conjK X.keep X.finite X.fixed X.colL S hS hUL (tableDimAt_not_old E hn h)
    exact LabelledName.cast_prop _ _ _ _ (fun _ _ _ N => N.EntriesIn S)
      ⟨fun o s u w => h₁ o s u w, fun x u w => h₂ false x u w, fun x u w => h₂ true x u w⟩

/-- **The carriers and readers of the labelled names of the table are algebraic** (for Lemma 14.32):
`labelledNameAt_entriesIn` at the algebraic numbers. -/
theorem labelledNameAt_algebraic (n : ℕ) (hn : n ∈ tableNames DL C) :
    (∀ o s u v, IsAlgebraic ℚ (((labelledNameAt X E n hn).carrier o).pass s u v)) ∧
      (∀ x u v, IsAlgebraic ℚ ((labelledNameAt X E n hn).reader.proj x u v)) ∧
      ∀ x u v, IsAlgebraic ℚ ((labelledNameAt X E n hn).readerDual.proj x u v) := by
  have chart := localChart_algebraic D DL DR C X.ex X.opposite X.fixes X.probes
  obtain ⟨h₁, h₂, h₃⟩ := labelledNameAt_entriesIn X E algebraicSubfield starClosed_algebraicSubfield
    (fun k y i => mem_algebraicSubfield.mpr (letterJ_algebraic E k y i))
    (fun s i j => mem_algebraicSubfield.mpr
      ((localProbeL D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).matrixPassage_algebraic (chart s) i j))
    (fun a i j => mem_algebraicSubfield.mpr (L.codeAtom_algebraic a i j))
    (fun s i j => mem_algebraicSubfield.mpr
      ((localProbeR D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).matrixPassage_algebraic (chart s) i j))
    (fun a i j => mem_algebraicSubfield.mpr (T.codeAtom_algebraic a i j))
    (fun tag c i j => mem_algebraicSubfield.mpr (carrierPassOperator_algebraic D DL DR C tag c i j))
    (fun tag y a => mem_algebraicSubfield.mpr (carrierCutChart_algebraic D DL DR C tag y a))
    (fun s i j => mem_algebraicSubfield.mpr
      ((localProbeL D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).passage_algebraic (chart s) i j))
    (fun s i j => mem_algebraicSubfield.mpr
      ((localProbeR D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).passage_algebraic (chart s) i j)) n hn
  exact ⟨fun o s u v => mem_algebraicSubfield.mp (h₁ o s u v), fun x u v => mem_algebraicSubfield.mp (h₂ x u v),
    fun x u v => mem_algebraicSubfield.mp (h₃ x u v)⟩

/-! ## The typed datum in the coordinates of the letters `E` -/

/-- **The datum of the typed names in the coordinates of the letters `E`** (for Lemma 14.32): the typed datum
of the labelled names of the table of `E` on the frame of the route, with the coupons given. -/
def typedDatumAt {K' : Type} [Field K'] {e : K' →+* ℂ} (coupons : ℕ) (couponWords : Fin coupons → Word × Word)
    (couponTable : Fin coupons → List ℕ → List ℕ → K') (table_algebraic : ∀ x, IsAlgebraic ℚ (e x)) :
    EvenDatumCore K' e (typedNames (ClassVariant D DL DR C) (tableNames DL C)) (typedDimOf (tableDimAt E)) :=
  typedDatum (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (tableNameSort DL C) (labelledNameAt X E)
    tableNames_pos (routeSort X) (routeResolution X) (routeSort_full X) (routeFamily_cross_algebraic X)
    (routeResolution_algebraic X) (fun n hn => (labelledNameAt_algebraic X E n hn).1)
    (fun n hn => (labelledNameAt_algebraic X E n hn).2.1) (fun n hn => (labelledNameAt_algebraic X E n hn).2.2)
    coupons couponWords couponTable table_algebraic (routeActualsAt X)

/-! ## The reference letters and their numbers -/

/-- **The reference letters of the route** (Theorem 14.1): letters of the table chosen over the field of the
datum, before the letters of the route. -/
def routeRefLetters : EvenTableLetters D DL DR C :=
  (exists_routeField (D := D) (DL := DL) (DR := DR) (C := C) (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    X.fixed).choose

/-- **The datum of the typed names in the reference coordinates**, without coupons. -/
def routeRefTD : EvenDatumCore (routeRefLetters X).K.K (routeRefLetters X).K.complexEmbedding
    (typedNames (ClassVariant D DL DR C) (tableNames DL C))
    (typedDimOf (tableDimAt (routeRefLetters X))) :=
  typedDatumAt X (routeRefLetters X) 0 Fin.elim0 Fin.elim0 (routeRefLetters X).K.isAlgebraic_complexEmbedding

/-- **The matrix units of the reference of the datum in the reference coordinates** (for Lemma 14.32). -/
def routeRefUnits : (routeRefTD X).complexData.ReferenceUnits :=
  ((routeRefTD X).complexData.exists_referenceUnits (routeRefTD X).complexData_laws
    (routeRefTD X).entries_algebraic).some

/-- **The letter lines of the datum in the reference coordinates** (Lemma 13.23). -/
def routeRefLines : (routeRefTD X).complexData.LetterLines (routeRefUnits X) :=
  (ComplexRecordData.exists_letterLines (routeRefTD X).complexData_laws (routeRefTD X).entries_algebraic
    (routeRefUnits X)).some

/-- **The numbers of the lines fixed before the letters** (for Lemma 14.32): the entries of the matrix units and of the
letter lines of the datum in the reference coordinates, and the reference coordinates of the letters. -/
def routeRefValues : Finset ℂ :=
  ComplexRecordData.moritaEntries (routeRefUnits X) (routeRefLines X) ∪
    Finset.univ.biUnion fun k => Finset.univ.image fun p : (Fin (entranceTableSegment D DL DR C k).arity →
      Fin q ⊕ Fin q) × Fin ((routeRefLetters X).dim (tableLetterIndex D DL DR k)) =>
        letterJ (routeRefLetters X) k p.1 p.2

/-- **The numbers of the lines fixed before the letters are algebraic** (for Lemma 14.13). -/
theorem routeRefValues_algebraic : ∀ z ∈ routeRefValues X, IsAlgebraic ℚ z := by
  intro z hz
  unfold routeRefValues at hz
  rcases Finset.mem_union.mp hz with h | h
  · exact ComplexRecordData.moritaEntries_algebraic (routeRefLines X) z h
  · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp h
    obtain ⟨⟨y, i⟩, -, rfl⟩ := Finset.mem_image.mp hk
    exact letterJ_algebraic (routeRefLetters X) k y i

end SymPlGH.Record.Direct
