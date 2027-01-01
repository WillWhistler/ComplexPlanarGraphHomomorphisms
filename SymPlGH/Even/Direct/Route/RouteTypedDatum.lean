module

public import SymPlGH.Even.Direct.Route.RouteDatumFacts
public import SymPlGH.Even.Direct.KeyNameIdentified
public import SymPlGH.Evaluation.Odd.Record.LetterTurnLines

/-!
# The datum of the typed names of the route

Lemma 14.24 (the labelled frame: the letters `(x, λ)` of the typed alphabet and the
twists by the copy reorders of the regular range), with Lemmas 14.24 and 14.32 (the carriers and readers of the names)
and Lemma 14.37 (coordinates in one fixed number field, stable under conjugation and containing every fixed constant).

Every name of the route is a labelled name (`routeLabelledName`). An old letter is the labelled name of its key in the
coordinates of its letter (`routeKeyLabelledName`): the carrier `W` of a tag read by the variant of its start with the
permutation of its carry, a current, a pad or a field current read by the atoms of the pointed code of its bank at its
root with the permutation one. The strand `A_R` is the rail of the shore R, and `A_L` and the host the rail of the shore
L, at the permutation one. The permutation of a name is that of its letter in the table (`tablePerm`), and its reading
code is read off the letters of the route before any typing (`routeNameSort`). The carriers and readers of the labelled
names have their entries in every conjugation-closed subfield containing the numbers of the route
(`routeLabelledName_entriesIn`), so they are algebraic and lie in the field of the letters.

The datum of the typed names of the route (`routeTD`) is the typed datum of these labelled names on the frame of the
route, with the typed coupons of the datum of the route (`routeTypedCouponsOf`) and the root of the frame
(`routeTD_root`). Its entries lie in the field of the letters (`routeTD_entries_range`, `routeTD_rangeSection`), and so
do the entries of the copy reorders (`routeTwistMem`), so the twist of the typed datum has its laws (`routeTwist_laws`).
Every code of the frame has a point (`routeTDPoint`). A name reads both orientations as lines or neither
(`routeLabelledName_isLine`), so the lines of the typed datum are closed under the dual (`routeTD_isLine_dual`,
`routeTD_isLine_dual_of`), and the genuine cups and caps of its line letters are line expressions
(`lineExpr_letterCupOf_of_dual`, `lineExpr_letterCapOf_of_dual`).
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

/-! ## The labelled names of the keys -/

/-- **The labelled name of a key in the coordinates of its letter** (for Lemma 14.32): the
carrier `W` of a tag read by the variant of the start of the tag with the permutation of its carry; a current, a pad
or a field current read by the atoms of the pointed code of its bank at its root, with the permutation one; each moved
to the coordinates of the letter of the key. -/
def routeKeyLabelledName : (k : EntranceTableKey D period phasePeriod DL DR) →
    LabelledName (R := ClassVariant D DL DR C) (routeCodes X) ((routeLetters X).dim (tableLetterIndex D DL DR k))
      (routeKeyPerm X k) (routeKeySort C k)
  | .inl (.inl tag) =>
      carrierLabelledName D DL DR C X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right X.conjK X.keep
        X.finite tag (anchor_of_column (opposite := X.opposite) X.colR)
        (anchor_of_column (opposite := X.opposite) X.colL) (tableProbeR D DL DR C X.fixed (nativeSourceOne C.large))
        X.colR X.colL (letterChange (routeLetters X) (.inl (.inl tag)))
        (letterChange_iso (routeLetters X) _) (letterChange_coiso (routeLetters X) _)
  | .inl (.inr (.inl x)) =>
      leftBankLabelledName D DL DR C X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right X.conjK X.keep
        X.finite x (Equiv.refl _) DL.root (localProbeL_vacuum D DL DR C X.ex X.opposite X.fixes X.probes X.fixed)
        (localFlipsL D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite
          X.colL) (letterChange (routeLetters X) (.inl (.inr (.inl x))))
        (letterChange_iso (routeLetters X) _) (letterChange_coiso (routeLetters X) _)
  | .inl (.inr (.inr y)) =>
      rightBankLabelledName D DL DR C X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right X.conjK
        X.keep X.finite y (Equiv.refl _) DR.root (localProbeR_vacuum D DL DR C X.ex X.opposite X.fixes X.probes X.fixed)
        (localFlipsR D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite
          X.colR) (letterChange (routeLetters X) (.inl (.inr (.inr y))))
        (letterChange_iso (routeLetters X) _) (letterChange_coiso (routeLetters X) _)
  | .inr (.inl (false, a, b)) =>
      leftBankLabelledName D DL DR C X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right X.conjK X.keep
        X.finite DL.identityBankLabel (Equiv.refl _) DL.root
        (localProbeL_vacuum D DL DR C X.ex X.opposite X.fixes X.probes X.fixed)
        (localFlipsL D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite
          X.colL) (letterChange (routeLetters X) (.inr (.inl (false, a, b))))
        (letterChange_iso (routeLetters X) _) (letterChange_coiso (routeLetters X) _)
  | .inr (.inl (true, a, b)) =>
      rightBankLabelledName D DL DR C X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right X.conjK
        X.keep X.finite DR.identityBankLabel (Equiv.refl _) DR.root
        (localProbeR_vacuum D DL DR C X.ex X.opposite X.fixes X.probes X.fixed)
        (localFlipsR D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite
          X.colR) (letterChange (routeLetters X) (.inr (.inl (true, a, b))))
        (letterChange_iso (routeLetters X) _) (letterChange_coiso (routeLetters X) _)
  | .inr (.inr (.inl (x, u))) =>
      leftBankLabelledName D DL DR C X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right X.conjK X.keep
        X.finite x (Equiv.refl _) DL.root (localProbeL_vacuum D DL DR C X.ex X.opposite X.fixes X.probes X.fixed)
        (localFlipsL D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite
          X.colL) (letterChange (routeLetters X) (.inr (.inr (.inl (x, u)))))
        (letterChange_iso (routeLetters X) _) (letterChange_coiso (routeLetters X) _)
  | .inr (.inr (.inr (y, u))) =>
      rightBankLabelledName D DL DR C X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right X.conjK
        X.keep X.finite y (Equiv.refl _) DR.root (localProbeR_vacuum D DL DR C X.ex X.opposite X.fixes X.probes X.fixed)
        (localFlipsR D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite
          X.colR) (letterChange (routeLetters X) (.inr (.inr (.inr (y, u)))))
        (letterChange_iso (routeLetters X) _) (letterChange_coiso (routeLetters X) _)

/-- **A letter off the old letters permutes the variants by one** (for Lemma 14.32). -/
theorem tablePerm_of_not_old {n : ℕ} (h : n ∉ (routeLetters X).oldLetters) (o : Bool) :
    tablePerm D DL DR C X.fixed X.finite (n, o) = 1 :=
  tablePerm_of_not_key D DL DR C X.fixed X.finite (n, o) fun k hk => by
    have hk' : tableLetterIndex D DL DR k = n := hk
    refine h ?_
    rw [← hk']
    exact ((routeLetters X).mem_oldLetters _).mpr ⟨k, rfl⟩

/-- **The code reading a name of the route** (Lemmas 13.23 and 14.24): at an old letter the code reading the
letter of its key, the pointed code of the shore R at the strand `A_R`, that of the shore L at `A_L` and the host. -/
def routeNameSort (n : ℕ) : VariantCode D DL DR C :=
  if n ∈ (routeLetters X).oldLetters then routeKeySort C ((routeLetters X).keyOf n)
  else if n = (routeLetters X).letterCount + 1 then .inr true else .inr false

/-- The sort of an old route name is the sort of its key. -/
theorem routeNameSort_old {n : ℕ} (h : n ∈ (routeLetters X).oldLetters) :
    routeNameSort X n = routeKeySort C ((routeLetters X).keyOf n) := by
  unfold routeNameSort
  rw [ite_eq_left h]

/-- The right strand name has the right rail sort. -/
theorem routeNameSort_strandR {n : ℕ} (h : n ∉ (routeLetters X).oldLetters)
    (hR : n = (routeLetters X).letterCount + 1) : routeNameSort X n = .inr true := by
  unfold routeNameSort
  rw [ite_eq_right h, ite_eq_left hR]

/-- The left strand and host names have the left rail sort. -/
theorem routeNameSort_strandL {n : ℕ} (h : n ∉ (routeLetters X).oldLetters)
    (hR : n ≠ (routeLetters X).letterCount + 1) : routeNameSort X n = .inr false := by
  unfold routeNameSort
  rw [ite_eq_right h, ite_eq_right hR]

/-! ## The labelled names of the route -/

variable (R : RouteTyping)

/-- A name off the old letters is a physical letter, of dimension `q`. -/
theorem routeName_dim_of_not_old {n : ℕ} (hn : n ∈ (routeKeyData X R).names)
    (h : n ∉ (routeTable X R).oldLetters) : (routeTable X R).alphabet.dim n = q := by
  rw [routeKeyData_names] at hn
  rcases List.mem_append.mp hn with hold | hphys
  · exact absurd hold h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hphys
    rcases hphys with rfl | rfl | rfl
    · exact (routeTable X R).dim_strand false
    · exact (routeTable X R).dim_strand true
    · exact (routeTable X R).dim_host

/-- **The labelled names of the route** (for Lemma 14.32): an old letter is the labelled
name of its key in the coordinates of its letter; the strand `A_R` is the rail of the shore R, and `A_L` and the host
the rail of the shore L (the host read in the chart of `A_L`), at the permutation one; each with the permutation of its
letter in the table and the code reading it. -/
def routeLabelledName (n : ℕ) (hn : n ∈ (routeKeyData X R).names) :
    LabelledName (R := ClassVariant D DL DR C) (routeCodes X) ((routeTable X R).alphabet.dim n)
      (tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X n) :=
  if h : n ∈ (routeTable X R).oldLetters then
    (routeKeyLabelledName X ((routeLetters X).keyOf n)).cast (routeName_dim_key X R h)
      ((tablePerm_index_routeKey X _).symm.trans
        (congrArg (fun m => tablePerm D DL DR C X.fixed X.finite (m, false)) ((routeLetters X).index_keyOf h)))
      (routeNameSort_old X h).symm
  else if hR : n = (routeTable X R).L.strandR then
    (rightRailLabelledName D DL DR C X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right X.conjK X.keep
      X.finite (localFlipsR D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite
        X.colR) (physicalChange (routeName_dim_of_not_old X R hn h)) (physicalChange_iso _)
      (physicalChange_coiso _)).cast rfl (tablePerm_of_not_old X h false).symm (routeNameSort_strandR X h hR).symm
  else
    (leftRailLabelledName D DL DR C X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right X.conjK X.keep
      X.finite (localFlipsL D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite
        X.colL) (physicalChange (routeName_dim_of_not_old X R hn h)) (physicalChange_iso _)
      (physicalChange_coiso _)).cast rfl (tablePerm_of_not_old X h false).symm (routeNameSort_strandL X h hR).symm

/-! ## The entries of the labelled names -/

/-- **The labelled name of a key has its entries in a conjugation-closed subfield** (Lemma 13.23 and
Theorem 14.1) when the
letter coordinates of the key, the probe passages and atoms of the pointed codes, and the code passages through the
carriers `W` and the charts of their packets have: they are those of the name of the key (`keyNameCarriers_mem`). -/
theorem routeKeyLabelledName_entriesIn (S : Subfield ℂ) (hS : SymPlGH.FieldEntries.StarClosed S)
    (k : EntranceTableKey D period phasePeriod DL DR) (hJ : ∀ y i, letterJ (routeLetters X) k y i ∈ S)
    (hL : ∀ s i j, (localProbeL D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).matrixPassage i j ∈ S)
    (hLa : ∀ a i j, L.split.codeAtom a i j ∈ S)
    (hR : ∀ s i j, (localProbeR D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).matrixPassage i j ∈ S)
    (hRa : ∀ a i j, T.split.codeAtom a i j ∈ S)
    (hW : ∀ tag c i j, (Classical.choose (carrierPass_letterReads D DL DR C tag) c).operator i j ∈ S)
    (hWc : ∀ tag y a, (C.packetAt DL.control tag).val.cut.chart y a ∈ S) :
    (routeKeyLabelledName X k).EntriesIn S := by
  obtain ⟨h₁, h₂⟩ := keyNameCarriers_mem D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK
    X.keep X.finite X.fixed (routeLetters X) X.colR X.colL S hS k hJ hL hLa hR hRa hW hWc
  rcases k with ((tag | x | y) | ⟨_ | _, a, c⟩ | (⟨x, u⟩ | ⟨y, u⟩))
  · refine ⟨fun o s u w => ?_, fun x u w => h₂ false x u w, fun x u w => h₂ true x u w⟩
    rcases o with _ | _
    · exact h₁ false s u w
    · exact h₁ true s u w
  all_goals exact ⟨fun o s u w => h₁ o s u w, fun x u w => h₂ false x u w, fun x u w => h₂ true x u w⟩

/-- **The labelled names of the route have their entries in a conjugation-closed subfield** (for Lemma 14.32) when the
letter coordinates of the table, the probe passages and atoms of the pointed codes, the code passages through the
carriers `W` and the charts of their packets, and the probe passages through the rails do. -/
theorem routeLabelledName_entriesIn (S : Subfield ℂ) (hS : SymPlGH.FieldEntries.StarClosed S)
    (hJ : ∀ k y i, letterJ (routeLetters X) k y i ∈ S)
    (hL : ∀ s i j, (localProbeL D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).matrixPassage i j ∈ S)
    (hLa : ∀ a i j, L.split.codeAtom a i j ∈ S)
    (hR : ∀ s i j, (localProbeR D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).matrixPassage i j ∈ S)
    (hRa : ∀ a i j, T.split.codeAtom a i j ∈ S)
    (hW : ∀ tag c i j, (Classical.choose (carrierPass_letterReads D DL DR C tag) c).operator i j ∈ S)
    (hWc : ∀ tag y a, (C.packetAt DL.control tag).val.cut.chart y a ∈ S)
    (hUL : ∀ s i j, (localProbeL D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).passage i j ∈ S)
    (hUR : ∀ s i j, (localProbeR D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).passage i j ∈ S)
    (n : ℕ) (hn : n ∈ (routeKeyData X R).names) : (routeLabelledName X R n hn).EntriesIn S := by
  unfold routeLabelledName
  split_ifs with h hR'
  · exact LabelledName.cast_prop _ _ _ _ (fun _ _ _ N => N.EntriesIn S)
      (routeKeyLabelledName_entriesIn X S hS _ (hJ _) hL hLa hR hRa hW hWc)
  · obtain ⟨h₁, h₂⟩ := railRNameCarriers_mem D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right
      X.conjK X.keep X.finite X.fixed X.colR S hS hUR (routeName_dim_of_not_old X R hn h)
    exact LabelledName.cast_prop _ _ _ _ (fun _ _ _ N => N.EntriesIn S)
      ⟨fun o s u w => h₁ o s u w, fun x u w => h₂ false x u w, fun x u w => h₂ true x u w⟩
  · obtain ⟨h₁, h₂⟩ := railLNameCarriers_mem D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right
      X.conjK X.keep X.finite X.fixed X.colL S hS hUL (routeName_dim_of_not_old X R hn h)
    exact LabelledName.cast_prop _ _ _ _ (fun _ _ _ N => N.EntriesIn S)
      ⟨fun o s u w => h₁ o s u w, fun x u w => h₂ false x u w, fun x u w => h₂ true x u w⟩

/-- **The carriers and readers of the labelled names of the route are algebraic** (for Lemma 14.32):
`routeLabelledName_entriesIn` at the algebraic numbers. -/
theorem routeLabelledName_algebraic (n : ℕ) (hn : n ∈ (routeKeyData X R).names) :
    (∀ o s u v, IsAlgebraic ℚ (((routeLabelledName X R n hn).carrier o).pass s u v)) ∧
      (∀ x u v, IsAlgebraic ℚ ((routeLabelledName X R n hn).reader.proj x u v)) ∧
      ∀ x u v, IsAlgebraic ℚ ((routeLabelledName X R n hn).readerDual.proj x u v) := by
  have chart := localChart_algebraic D DL DR C X.ex X.opposite X.fixes X.probes
  obtain ⟨h₁, h₂, h₃⟩ := routeLabelledName_entriesIn X R algebraicSubfield starClosed_algebraicSubfield
    (fun k y i => mem_algebraicSubfield.mpr (letterJ_algebraic (routeLetters X) k y i))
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

/-- The carriers of the labelled names are algebraic. -/
theorem routeLabelled_carrier_algebraic (n : ℕ) (hn : n ∈ (routeKeyData X R).names) (o : Bool)
    (s : VariantCode D DL DR C) (u v) : IsAlgebraic ℚ (((routeLabelledName X R n hn).carrier o).pass s u v) :=
  (routeLabelledName_algebraic X R n hn).1 o s u v

/-- The readers of the labelled names are algebraic. -/
theorem routeLabelled_reader_algebraic (n : ℕ) (hn : n ∈ (routeKeyData X R).names) (x u v) :
    IsAlgebraic ℚ ((routeLabelledName X R n hn).reader.proj x u v) :=
  (routeLabelledName_algebraic X R n hn).2.1 x u v

/-- The dual readers of the labelled names are algebraic. -/
theorem routeLabelled_readerDual_algebraic (n : ℕ) (hn : n ∈ (routeKeyData X R).names) (x u v) :
    IsAlgebraic ℚ ((routeLabelledName X R n hn).readerDual.proj x u v) :=
  (routeLabelledName_algebraic X R n hn).2.2 x u v

/-- **The labelled names of the route lie in the field of its letters** (for Lemma 14.32). -/
theorem routeLabelledName_range (n : ℕ) (hn : n ∈ (routeKeyData X R).names) :
    (routeLabelledName X R n hn).EntriesIn (routeRange X) :=
  routeLabelledName_entriesIn X R (routeRange X) (starClosed_routeRange X) (fun k => letterJ_mem X k)
    (fun s i j => mem_routeRange_of_bankLValues X (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, mem_matrixEntries.mpr ⟨i, j, rfl⟩⟩)))
    (fun a i j => mem_routeRange_of_bankLValues X (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, mem_matrixEntries.mpr ⟨i, j, rfl⟩⟩)))
    (fun s i j => mem_routeRange_of_bankRValues X (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, mem_matrixEntries.mpr ⟨i, j, rfl⟩⟩)))
    (fun a i j => mem_routeRange_of_bankRValues X (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, mem_matrixEntries.mpr ⟨i, j, rfl⟩⟩)))
    (fun _ c i j => mem_routeRange_of_tagValues X (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, mem_matrixEntries.mpr ⟨i, j, rfl⟩⟩)))
    (fun _ y a => mem_routeRange_of_tagValues X (Finset.mem_union_right _ (mem_matrixEntries.mpr ⟨y, a, rfl⟩)))
    (fun s i j => mem_routeRange_of_railValues X (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, mem_matrixEntries.mpr ⟨i, j, rfl⟩⟩)))
    (fun s i j => mem_routeRange_of_railValues X (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, mem_matrixEntries.mpr ⟨i, j, rfl⟩⟩))) n hn

/-! ## The datum of the typed names -/

/-- **The datum of the typed names of the route** (for Lemma 14.32): the typed datum of the labelled names
of the route on the frame of the route, with the typed coupons of the datum of the route. -/
def routeTD : EvenDatumCore (routeLetters X).K.K (routeLetters X).K.complexEmbedding
    (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names) (typedDimOf (routeTable X R).alphabet.dim) :=
  typedDatum (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X R)
    (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X) (routeFamily_cross_algebraic X)
    (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R) (routeLabelled_reader_algebraic X R)
    (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X R).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (routeDatumAt X R).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (routeDatumAt X R).table_algebraic (routeActualsAt X)

/-- **The coupons of the typed datum are the typed coupons of the datum of the route** (Lemma 13.25). -/
theorem routeTypedCouponsOf :
    TypedCouponsOf (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X R) :=
  typedCouponsOf_typedDatum (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
    (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
    (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
    (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R) (routeActualsAt X)
    (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X R)

/-- **Every entry of the typed datum of the route lies in the field of its letters** (Lemma 14.37): the
frame parts are those of the frame of the route, the typed names carry the entries of the labelled names, the coupons
are read from the table and the genuine cups and caps have the entries `0` and `1`. -/
theorem routeTD_entries_range : ∀ z ∈ (routeTD X R).complexData.entries, z ∈ routeRange X := by
  have hframe := fun z (hz : z ∈ (frameDatumAt (routeResolution X) (routeRoot X) (routeReading X)).entries) =>
    mem_routeRange_of_frame X hz
  have hN : ∀ i, NameCarriers.EntriesIn (routeRange X) (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X R) i) :=
    fun _ => LabelledName.typed_entriesIn _ _ (routeLabelledName_range X R _ _) _
  intro z hz
  exact oldFrameDatumAt_entries_mem (routeTD X R).resolution
    (2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length) (routeTD X R).dim
    (routeTD X R).letterCarrier dualAt (routeTD X R).inputs (routeTD X R).letterReader (routeRange X)
    (starClosed_routeRange X) (routeRoot X) (routeReading X)
    (fun i p => hframe _ ((frameDatumAt _ _ _).mul_mem i p)) (fun i => hframe _ ((frameDatumAt _ _ _).unit_mem i))
    (fun g i j => hframe _ ((frameDatumAt _ _ _).slotAction_mem g i j))
    (fun i => hframe _ ((frameDatumAt _ _ _).root_mem i)) (fun i => hframe _ ((frameDatumAt _ _ _).reading_mem i))
    (fun x i => routeValues_mem X (.inl (.inr (.inl (x, i)))))
    (fun s i x t => routeValues_mem X (.inl (.inr (.inr ⟨s, i, x, t⟩))))
    (fun a => (hN (nameOf a)).1 (orientOf a)) (fun a => (hN (nameOf a)).2 (orientOf a))
    (fun _ _ _ => ⟨_, rfl⟩) (fun _ _ _ => SymPlGH.FieldEntries.indicator _)
    (fun _ _ _ => SymPlGH.FieldEntries.indicator _) z hz

/-- **The typed datum of the route is read in the field of its letters** (for Lemma 14.32). -/
theorem routeTD_rangeSection : ∀ z ∈ (routeTD X R).complexData.entries,
    (routeLetters X).K.complexEmbedding (rangeSection (routeLetters X).K z) = z := fun z hz =>
  rangeSection_spec _ (routeTD_entries_range X R z hz)

/-- **The laws of the typed datum of the route** in the field of its letters, with its conjugation. -/
theorem routeTD_laws :
    ((routeTD X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).Laws :=
  (routeTD X R).datum_laws (routeTD_rangeSection X R) (routeLetters X).conj_emb

/-! ## The twist -/

/-- **The entries of the copy reorders of the route lie in the field of its letters** (Lemma 14.24). -/
theorem routeTwistMem (t : Equiv.Perm (ClassVariant D DL DR C)) (i j : Fin (routeRank X)) :
    copyReorderComp (routeCodes X) (routeSort X)
        (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)) (routeResolution X) t i j ∈
      routeRange X :=
  mem_routeRange_of_reorderEntries X (Finset.mem_image.mpr ⟨(t, i, j), Finset.mem_univ _, rfl⟩)

/-- **The twist of the datum of the typed names of the route** (Lemma 14.24): the copy reorders of the
regular range read in the field of the letters. -/
def routeTwist (t : Equiv.Perm (ClassVariant D DL DR C)) :
    Matrix ((routeTD X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).Reg
      ((routeTD X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).Reg
      (routeLetters X).K.K :=
  typedTwist (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X R)
    (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X) (routeFamily_cross_algebraic X)
    (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R) (routeLabelled_reader_algebraic X R)
    (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X R).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (routeDatumAt X R).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (routeDatumAt X R).table_algebraic (routeActualsAt X) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) t

/-- **The twist laws of the typed datum of the route** (Lemma 14.24). -/
theorem routeTwist_laws :
    TwistLaws ((routeTD X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
      (routeTwist X R) (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
        (routeSort_full X))) :=
  typedTwist_laws (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X R)
    (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X) (routeFamily_cross_algebraic X)
    (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R) (routeLabelled_reader_algebraic X R)
    (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X R).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (routeDatumAt X R).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (routeDatumAt X R).table_algebraic (routeActualsAt X) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routeTD_rangeSection X R) (routeTD_laws X R)
    (fun t i j => rangeSection_spec _ (routeTwistMem X t i j))

/-! ## The standing laws of the typed letters -/

/-- **A point of every code of the frame of the typed datum**: the family of the typed datum is the family of the
route. -/
def routeTDPoint (s : VariantCode D DL DR C) : (routeTD X R).family.X s := Classical.choice (routeX_nonempty X s)

/-- **The labelled name of a key reads both orientations as lines** (Lemma 13.23): the currents,
pads, field currents and
carriers `W` read both orientations as lines. -/
theorem routeKeyLabelledName_isLine (k : EntranceTableKey D period phasePeriod DL DR) (o : Bool) :
    (routeKeyLabelledName X k).isLine (!o) ↔ (routeKeyLabelledName X k).isLine o := by
  rcases k with ((tag | x | y) | ⟨_ | _, a, c⟩ | (⟨x, u⟩ | ⟨y, u⟩)) <;> cases o <;> exact Iff.rfl

/-- **A name of the route reads both orientations as lines or neither** (Lemma 13.23): the old letters read both as
lines, the rails and the host neither. -/
theorem routeLabelledName_isLine (n : ℕ) (hn : n ∈ (routeKeyData X R).names) (o : Bool) :
    (routeLabelledName X R n hn).isLine (!o) ↔ (routeLabelledName X R n hn).isLine o := by
  unfold routeLabelledName
  split_ifs with h hR
  · exact LabelledName.cast_prop _ _ _ _ (fun _ _ _ N => N.isLine (!o) ↔ N.isLine o)
      (routeKeyLabelledName_isLine X _ o)
  · exact LabelledName.cast_prop _ _ _ _ (fun _ _ _ N => N.isLine (!o) ↔ N.isLine o) (by cases o <;> exact Iff.rfl)
  · exact LabelledName.cast_prop _ _ _ _ (fun _ _ _ N => N.isLine (!o) ↔ N.isLine o) (by cases o <;> exact Iff.rfl)

/-- **The lines of names reading both orientations as lines or neither are closed under the dual** (Lemma 13.23). -/
theorem EvenDatumCore.nameIsLine_dualAt {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {names : List ℕ}
    {dimOf : ℕ → ℕ} (N : ∀ i : Fin names.length, NameCarriers F (dimOf names[i]))
    (hN : ∀ i o, (N i).isLine (!o) ↔ (N i).isLine o) (j : Fin (2 * names.length)) :
    EvenDatumCore.nameIsLine N (dualAt j) ↔ EvenDatumCore.nameIsLine N j := by
  have key : ∀ x i : Fin names.length, x = i → ∀ o, ((N x).isLine o ↔ (N i).isLine o) := by
    intro x i h o
    subst h
    exact Iff.rfl
  unfold EvenDatumCore.nameIsLine
  refine (key _ _ (nameOf_dualAt j) _).trans ?_
  rw [show orientOf (dualAt j) = !orientOf j by simp [dualAt]]
  exact hN _ _

/-- **The lines of the typed datum of the route are closed under the dual** (Lemma 13.23): the typed
names have the lines
of the labelled names, which read both orientations as lines or neither. -/
theorem routeTD_isLine_dual (b : Fin (2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length))
    (hb : EvenDatumCore.nameIsLine (typedNameCarriers (fun n => tablePerm D DL DR C X.fixed X.finite (n, false))
      (routeNameSort X) (routeLabelledName X R)) b) :
    EvenDatumCore.nameIsLine (typedNameCarriers (fun n => tablePerm D DL DR C X.fixed X.finite (n, false))
      (routeNameSort X) (routeLabelledName X R)) (dualAt b) := by
  refine (EvenDatumCore.nameIsLine_dualAt _ (fun i o => ?_) b).mpr hb
  unfold typedNameCarriers
  rw [LabelledName.typed_isLine]
  exact routeLabelledName_isLine X R _ _ o

variable {X R} {f : ℂ → (routeLetters X).K.K} {conj : (routeLetters X).K.K →+* (routeLetters X).K.K}
  {laws : ((routeTD X R).datum f conj).Laws} (Mo : MoritaLines ((routeTD X R).datum f conj) laws)
  (hMo : Mo.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
    (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X R)))

include hMo in
/-- **The Morita lines of the typed datum whose lines are those of the typed names are closed under the dual**
(Lemma 13.23): with `lineExpr_letterCupOf_of_dual` and `lineExpr_letterCapOf_of_dual` the genuine
cups and caps of a line
letter of the typed datum and of its dual are line expressions. -/
theorem routeTD_isLine_dual_of (j : Fin ((routeTD X R).datum f conj).letters) (hj : Mo.isLine j) :
    Mo.isLine (((routeTD X R).datum f conj).dual j) := by
  rw [hMo] at hj ⊢
  exact routeTD_isLine_dual X R j hj

end SymPlGH.Record.Direct
