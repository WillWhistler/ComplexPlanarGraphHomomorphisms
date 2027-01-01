module

public import SymPlGH.Paper.Section14PlusDirectionsPlusCong
public import SymPlGH.Paper.Section14PlusDirSteps

/-!
# The canonical list of the directions of the expansion (Lemma 14.56)

A list of the directions of the station rows of the discs of the expansion at ports of at most `N` letters whose
entries are their own directions (`lineDir`): the directions of the entries of the list of Lemma 14.56
(`plusDirections_exists`), each once (`plusDirectionsCanon_exists`). So two entries on one line are equal, and a
value on the line of an entry has that entry as its direction.

* `plusDirRCanon`, `plusDirCanon`: the length and the entries of the list;
* `plusDirCanon_injective`, `plusDirCanon_lineDir`, `plusDirCanon_spec`: the list is injective, its entries are their
  own directions, and it contains the direction of every station row at ports of at most `N` letters;
* `plusDirCanon_eq_lineDir_of_smul`: an entry on the line of a value is the direction of the value.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms

/-- **The canonical directions of the expansion** at ports of at most `N` letters (Lemma 14.56): an injective list
whose entries are their own directions and which contains the direction of every station row of every disc. -/
theorem plusDirectionsCanon_exists (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ) :
    ∃ (r : ℕ) (dir : Fin r → (𝐌).PRow), r ≤ plusDirR X Cf finite N ∧ Function.Injective dir ∧
      (∀ i, lineDir (routeLetters X).K.K (dir i) = dir i) ∧
      (∀ j, lineDir (routeLetters X).K.K (plusDir X Cf finite N j) ∈ Set.range dir) ∧
      ∀ (ρ : Equiv.Perm 𝐕) {u v : List (Fin (𝐔).letters)} (e : Expr (𝐔).signature u v)
        (μ : Expr.Labels 𝐏 (𝐫𝐝) e), u.length ≤ N → ∀ (tw : TSel (𝐫𝐝)) (hw : tw.letters = v),
          (∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw (leftLift (𝐓𝐋𝐔).σ v ρ), (𝐌).isLine y.1) → ∀ c : Fin (𝐌).blocks,
            lineDir (routeLetters X).K.K (stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ
              ((𝐔).toMirrors e) ((𝐔).labelsToMirrors e μ) tw hw c) ∈ Set.range dir := by
  let S : Finset (𝐌).PRow := Finset.univ.image fun i => lineDir (routeLetters X).K.K (plusDir X Cf finite N i)
  refine ⟨S.card, fun i => (S.equivFin.symm i).1, ?_, ?_, ?_, ?_, ?_⟩
  · calc S.card ≤ (Finset.univ : Finset (Fin (plusDirR X Cf finite N))).card := Finset.card_image_le
      _ = plusDirR X Cf finite N := by simp
  · intro i j h
    exact S.equivFin.symm.injective (Subtype.ext h)
  · intro i
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (S.equivFin.symm i).2
    show lineDir (routeLetters X).K.K (S.equivFin.symm i).1 = (S.equivFin.symm i).1
    rw [← hj, lineDir_lineDir]
  · intro j
    refine ⟨S.equivFin ⟨_, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
  · intro ρ u v e μ hu tw hw hl c
    obtain ⟨j, hj⟩ := plusDir_spec X Cf finite N ρ e μ hu tw hw hl c
    have hmem : lineDir (routeLetters X).K.K (stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ
        ((𝐔).toMirrors e) ((𝐔).labelsToMirrors e μ) tw hw c) ∈ S := by
      refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
      rw [hj, lineDir_lineDir]
    refine ⟨S.equivFin ⟨_, hmem⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]

/-- **The number of the canonical directions of the expansion** at ports of at most `N` letters. -/
def plusDirRCanon (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ) : ℕ :=
  (plusDirectionsCanon_exists X Cf finite N).choose

/-- **The canonical directions of the expansion** at ports of at most `N` letters (Lemma 14.56). -/
def plusDirCanon (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ) :
    Fin (plusDirRCanon X Cf finite N) → (𝐌).PRow :=
  (plusDirectionsCanon_exists X Cf finite N).choose_spec.choose

theorem plusDirCanon_injective (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ) :
    Function.Injective (plusDirCanon X Cf finite N) :=
  (plusDirectionsCanon_exists X Cf finite N).choose_spec.choose_spec.2.1

/-- **Every canonical direction is its own direction.** -/
theorem plusDirCanon_lineDir (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
    (i : Fin (plusDirRCanon X Cf finite N)) :
    lineDir (routeLetters X).K.K (plusDirCanon X Cf finite N i) = plusDirCanon X Cf finite N i :=
  (plusDirectionsCanon_exists X Cf finite N).choose_spec.choose_spec.2.2.1 i

/-- **The canonical list contains the direction of every station row** at ports of at most `N` letters. -/
theorem plusDirCanon_spec (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
    (ρ : Equiv.Perm 𝐕) {u v : List (Fin (𝐔).letters)} (e : Expr (𝐔).signature u v)
    (μ : Expr.Labels 𝐏 (𝐫𝐝) e) (hu : u.length ≤ N) (tw : TSel (𝐫𝐝)) (hw : tw.letters = v)
    (hl : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw (leftLift (𝐓𝐋𝐔).σ v ρ), (𝐌).isLine y.1) (c : Fin (𝐌).blocks) :
    lineDir (routeLetters X).K.K (stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ
      ((𝐔).toMirrors e) ((𝐔).labelsToMirrors e μ) tw hw c) ∈ Set.range (plusDirCanon X Cf finite N) :=
  (plusDirectionsCanon_exists X Cf finite N).choose_spec.choose_spec.2.2.2.2 ρ e μ hu tw hw hl c

/-- **The direction of every entry of the list of Lemma 14.56 is a canonical direction.** -/
theorem plusDirCanon_of_plusDir_entry (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
    (j : Fin (plusDirR X Cf finite N)) :
    lineDir (routeLetters X).K.K (plusDir X Cf finite N j) ∈ Set.range (plusDirCanon X Cf finite N) :=
  (plusDirectionsCanon_exists X Cf finite N).choose_spec.choose_spec.2.2.2.1 j

/-- **A direction among the directions of Lemma 14.56 is a canonical direction**: so every fact placing the direction of
a value among `plusDir N` places it among `plusDirCanon N`. -/
theorem plusDirCanon_of_plusDir (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
    {w : (𝐌).PRow} (h : lineDir (routeLetters X).K.K w ∈ Set.range (plusDir X Cf finite N)) :
    lineDir (routeLetters X).K.K w ∈ Set.range (plusDirCanon X Cf finite N) := by
  obtain ⟨j, hj⟩ := h
  have e := plusDirCanon_of_plusDir_entry X Cf finite N j
  rwa [hj, lineDir_lineDir] at e

/-- **A direction among the directions of Lemma 14.56 lies in every list containing the canonical directions.** -/
theorem plusDirCanon_range_of_plusDir (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
    {r' : ℕ} {dir : Fin r' → (𝐌).PRow} (hdir : Set.range (plusDirCanon X Cf finite N) ⊆ Set.range dir)
    {w : (𝐌).PRow} (h : lineDir (routeLetters X).K.K w ∈ Set.range (plusDir X Cf finite N)) :
    lineDir (routeLetters X).K.K w ∈ Set.range dir :=
  hdir (plusDirCanon_of_plusDir X Cf finite N h)

/-- **A canonical direction on the line of a value is the direction of the value.** -/
theorem plusDirCanon_eq_lineDir_of_smul (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType)
    (N : ℕ) (i : Fin (plusDirRCanon X Cf finite N)) {w : (𝐌).PRow} {c : (routeLetters X).K.K} (hc : c ≠ 0)
    (hw : w = c • plusDirCanon X Cf finite N i) : plusDirCanon X Cf finite N i = lineDir (routeLetters X).K.K w := by
  rw [hw, lineDir_smul hc, plusDirCanon_lineDir]

/-- **The number of the canonical directions is at most that of the directions of Lemma 14.56.** -/
theorem plusDirRCanon_le (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ) :
    plusDirRCanon X Cf finite N ≤ plusDirR X Cf finite N :=
  (plusDirectionsCanon_exists X Cf finite N).choose_spec.choose_spec.1

/-- **The canonical directions padded by zeros to the length of the directions of Lemma 14.56.** -/
def plusDirCanonP (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
    (i : Fin (plusDirR X Cf finite N)) : (𝐌).PRow :=
  if h : i.val < plusDirRCanon X Cf finite N then plusDirCanon X Cf finite N ⟨i.val, h⟩ else 0

/-- **Every padded canonical direction is its own direction.** -/
theorem plusDirCanonP_lineDir (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
    (i : Fin (plusDirR X Cf finite N)) :
    lineDir (routeLetters X).K.K (plusDirCanonP X Cf finite N i) = plusDirCanonP X Cf finite N i := by
  unfold plusDirCanonP
  split_ifs
  · exact plusDirCanon_lineDir X Cf finite N _
  · exact lineDir_zero

/-- **Two padded canonical directions that agree and do not vanish are at one index.** -/
theorem plusDirCanonP_injOn (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
    {i j : Fin (plusDirR X Cf finite N)} (h : plusDirCanonP X Cf finite N i = plusDirCanonP X Cf finite N j)
    (hne : plusDirCanonP X Cf finite N i ≠ 0) : i = j := by
  unfold plusDirCanonP at h hne
  by_cases hi : i.val < plusDirRCanon X Cf finite N
  · by_cases hj : j.val < plusDirRCanon X Cf finite N
    · rw [dif_pos hi, dif_pos hj] at h
      exact Fin.ext (by simpa using plusDirCanon_injective X Cf finite N h)
    · rw [dif_pos hi, dif_neg hj] at h
      rw [dif_pos hi] at hne
      exact absurd h hne
  · rw [dif_neg hi] at hne
    exact absurd rfl hne

/-- **The padded canonical directions contain every canonical direction.** -/
theorem plusDirCanon_range_sub_P (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ) :
    Set.range (plusDirCanon X Cf finite N) ⊆ Set.range (plusDirCanonP X Cf finite N) := by
  rintro _ ⟨i, rfl⟩
  refine ⟨⟨i.val, lt_of_lt_of_le i.isLt (plusDirRCanon_le X Cf finite N)⟩, ?_⟩
  unfold plusDirCanonP
  rw [dif_pos i.isLt]

/-- **The padded canonical list contains the direction of every station row** at ports of at most `N` letters. -/
theorem plusDirCanonP_spec (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
    (ρ : Equiv.Perm 𝐕) {u v : List (Fin (𝐔).letters)} (e : Expr (𝐔).signature u v)
    (μ : Expr.Labels 𝐏 (𝐫𝐝) e) (hu : u.length ≤ N) (tw : TSel (𝐫𝐝)) (hw : tw.letters = v)
    (hl : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw (leftLift (𝐓𝐋𝐔).σ v ρ), (𝐌).isLine y.1) (c : Fin (𝐌).blocks) :
    lineDir (routeLetters X).K.K (stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ
      ((𝐔).toMirrors e) ((𝐔).labelsToMirrors e μ) tw hw c) ∈ Set.range (plusDirCanonP X Cf finite N) :=
  plusDirCanon_range_sub_P X Cf finite N (plusDirCanon_spec X Cf finite N ρ e μ hu tw hw hl c)

/-- **A direction among the directions of Lemma 14.56 is a padded canonical direction.** -/
theorem plusDirCanonP_of_plusDir (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
    {w : (𝐌).PRow} (h : lineDir (routeLetters X).K.K w ∈ Set.range (plusDir X Cf finite N)) :
    lineDir (routeLetters X).K.K w ∈ Set.range (plusDirCanonP X Cf finite N) :=
  plusDirCanon_range_sub_P X Cf finite N (plusDirCanon_of_plusDir X Cf finite N h)

/-- **A direction among the directions of Lemma 14.56 lies in every list containing the padded canonical
directions.** -/
theorem plusDirCanonP_range_of_plusDir (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType)
    (N : ℕ) {r' : ℕ} {dir : Fin r' → (𝐌).PRow} (hdir : Set.range (plusDirCanonP X Cf finite N) ⊆ Set.range dir)
    {w : (𝐌).PRow} (h : lineDir (routeLetters X).K.K w ∈ Set.range (plusDir X Cf finite N)) :
    lineDir (routeLetters X).K.K w ∈ Set.range dir :=
  hdir (plusDirCanonP_of_plusDir X Cf finite N h)

end SymPlGH.Paper.Section14Record
