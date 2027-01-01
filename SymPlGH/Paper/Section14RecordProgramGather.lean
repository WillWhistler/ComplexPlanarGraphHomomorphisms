module

public import SymPlGH.Paper.Section14RecordProgramRotTablesP
public import SymPlGH.Paper.Section14RecordProgramGatherKeys
public import SymPlGH.Paper.Section14RecordKitFormOpsInst
public import SymPlGH.Paper.Section14RecordProgramFormsMachines
public import SymPlGH.Evaluation.Odd.Record.ColourCodes

/-!
# The gather maps at the route, by machines (proof of Lemma 14.23)

The normal form of the four factors `N₁'`, `N₁`, `N₂'`, `N₂` of a gather map is read off in two steps
(`gatherVac_eq`): the left factor is `N₁` joined to `N₂` (`optJoin`), the right one is `N₁'` joined to `N₂'` after
it crosses `N₁` (`optCross`). The join of two vacua and the crossing are fixed finite tables on the currents of the
vacua, and a vacuum alone passes through. So the gathered bank wires are computed by machines (`gatherRP`,
`gatherLP`); each is at most a fixed number or at most a fixed number more than one of the four wires
(`gatherRP_le`, `gatherLP_le`). The label of a gather map is arithmetic in the codes of the vacua (`gatherTagP`). The
constant of a gather map depends on the four vacua only through their currents (`gatherConst_alike`), so its index
is a fixed finite table on them (`gatherConstP`). The wire of a bank wire type is the type itself (`wireP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
  SymPlGH.Paper.Section14Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run natMulProgram natMulProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run)
open SymPlGH.Evaluation.Odd.Record (natPairProgram natPairProgram_run)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-! ## The normal form of four factors in two steps -/

/-- The addresses of the fusion of the gather maps. -/
abbrev gatherFA : FuseAddrs := (routeExtraction X).fuseAddrsOf [] (routeExtraction X).vacLetters [] []

/-- The word a vacuum of the current `ℓ` of the left shore makes a right factor cross. -/
def gatherCrossWord (ℓ : ℕ) : Word := (gatherWords X).word ((gatherFA X).letter ℓ true)

/-- An optional vacuum joined to an optional factor of its shore. -/
def optJoin (o₁ o₂ : Option ℕ) : Option ℕ :=
  match o₁ with
  | none => o₂
  | some ω => (routeExtraction X).vjoinF ω o₂

/-- An optional factor of the right shore after it crosses an optional vacuum of the left shore. -/
def optCross (o₁ o₂ : Option ℕ) : Option ℕ :=
  match o₁ with
  | none => o₂
  | some ω => (routeExtraction X).crossF (gatherCrossWord X ((routeExtraction X).vacLetter ω)) o₂

/-- **The normal form of the four factors of a gather map, in two steps.** -/
theorem gatherVac_eq (a b c d : Option ℕ) :
    (routeExtraction X).vnormF (gatherFA X) (gatherWords X) (gatherFactors a b c d) =
      (optJoin X a (optCross X b c), optJoin X b d) := by
  have hc : ∀ Xw : Word, (routeExtraction X).crossF Xw none = none := by
    intro Xw; unfold ReplayTable.FoldedExtraction.crossF; split <;> rfl
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [ReplayTable.FoldedExtraction.vnormF, ReplayTable.FoldedExtraction.vprependF, optJoin, optCross, hc,
      ReplayTable.FoldedExtraction.vjoinF, gatherCrossWord, ite_true, ite_false, Bool.false_eq_true]

/-! ## The tables of the join and the crossing -/

/-- The pairs of currents. -/
def pairKeys : List (ℕ × ℕ) := (currentKeys X).flatMap fun a => (currentKeys X).map fun b => (a, b)

theorem mem_pairKeys (ω₁ ω₂ : ℕ) :
    ((routeExtraction X).vacLetter ω₁, (routeExtraction X).vacLetter ω₂) ∈ pairKeys X :=
  List.mem_flatMap.2 ⟨_, vacLetter_mem X ω₁, List.mem_map.2 ⟨_, vacLetter_mem X ω₂, rfl⟩⟩

/-- The vacuum of the product current of two currents, by a table. -/
def joinTabP : Program (ℕ × ℕ) ℕ (prodBitEncoding NB NB) NB :=
  fixedFiniteValueTableProgram (prodBitEncoding NB NB) NB (pairKeys X)
    (fun k => (routeExtraction X).vacuumOf ((routeExtraction X).productLetter k.1 k.2)) 0

theorem joinTabP_run (ω₁ ω₂ : ℕ) :
    (joinTabP X).run ((routeExtraction X).vacLetter ω₁, (routeExtraction X).vacLetter ω₂) =
      (routeExtraction X).vacuumOf
        ((routeExtraction X).productLetter ((routeExtraction X).vacLetter ω₁) ((routeExtraction X).vacLetter ω₂)) :=
  fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (mem_pairKeys X ω₁ ω₂)

/-- Whether a vacuum of a current crosses the empty word, by a table. -/
def emptyTabProgram : Program ℕ Bool NB BB :=
  fixedFiniteValueTableProgram NB BB (currentKeys X) (fun ℓ => (gatherCrossWord X ℓ).isEmpty) false

theorem emptyTabP_run (ω : ℕ) :
    (emptyTabProgram X).run ((routeExtraction X).vacLetter ω) = (gatherCrossWord X ((routeExtraction X).vacLetter ω)).isEmpty :=
  fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (vacLetter_mem X ω)

/-- The vacuum of a current carried across the crossing word of a current, by a table. -/
def crossTabP : Program (ℕ × ℕ) ℕ (prodBitEncoding NB NB) NB :=
  fixedFiniteValueTableProgram (prodBitEncoding NB NB) NB (pairKeys X)
    (fun k => (routeExtraction X).vacuumOf ((routeExtraction X).transported (gatherCrossWord X k.1) k.2)) 0

theorem crossTabP_run (ω₁ ω₂ : ℕ) :
    (crossTabP X).run ((routeExtraction X).vacLetter ω₁, (routeExtraction X).vacLetter ω₂) =
      (routeExtraction X).vacuumOf ((routeExtraction X).transported (gatherCrossWord X ((routeExtraction X).vacLetter ω₁))
        ((routeExtraction X).vacLetter ω₂)) :=
  fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (mem_pairKeys X ω₁ ω₂)

/-! ## Machines on optional vacua -/

section Opt

variable {J : Type} {eJ : BitEncoding J}

/-- Whether an optional number is present. -/
def gIsSomeP (o : Program J (Option ℕ) eJ optNB) : Program J Bool eJ BB := (optionIsSome NB).comp o

/-- An optional number, `0` when absent. -/
def gGetP (o : Program J (Option ℕ) eJ optNB) : Program J ℕ eJ NB := (optionGetD NB 0).comp o

/-- A present number. -/
def gSomeP (x : Program J ℕ eJ NB) : Program J (Option ℕ) eJ optNB := (optionSome NB).comp x

/-- The current of a vacuum, read with the input. -/
def gVLP (x : Program J ℕ eJ NB) : Program J ℕ eJ NB := (vacLetterProgram X).comp x

@[simp] theorem gIsSomeP_run (o : Program J (Option ℕ) eJ optNB) (j : J) : (gIsSomeP o).run j = (o.run j).isSome :=
  rfl

@[simp] theorem gGetP_run (o : Program J (Option ℕ) eJ optNB) (j : J) : (gGetP o).run j = (o.run j).getD 0 := rfl

@[simp] theorem gSomeP_run (x : Program J ℕ eJ NB) (j : J) : (gSomeP x).run j = some (x.run j) := rfl

@[simp] theorem gVLP_run (x : Program J ℕ eJ NB) (j : J) :
    (gVLP X x).run j = (routeExtraction X).vacLetter (x.run j) := by
  simp [gVLP, vacLetterProgram_run]

/-- **The join of two optional vacua, by a machine.** -/
def optJoinP (o₁ o₂ : Program J (Option ℕ) eJ optNB) : Program J (Option ℕ) eJ optNB :=
  ifProgram (gIsSomeP o₁) (ifProgram (gIsSomeP o₂) (gSomeP ((joinTabP X).comp ((gVLP X (gGetP o₂)).fanout (gVLP X (gGetP o₁)))))
    o₁) o₂

theorem optJoinP_run (o₁ o₂ : Program J (Option ℕ) eJ optNB) (j : J) :
    (optJoinP X o₁ o₂).run j = optJoin X (o₁.run j) (o₂.run j) := by
  simp only [optJoinP, ifProgram_run, gIsSomeP_run, gSomeP_run, Program.comp_run, Program.fanout_run,
    gVLP_run, gGetP_run]
  rcases (o₁.run j).eq_none_or_eq_some with h₁ | ⟨ω, h₁⟩ <;>
    rcases (o₂.run j).eq_none_or_eq_some with h₂ | ⟨ω₂, h₂⟩ <;>
    simp [h₁, h₂, optJoin, ReplayTable.FoldedExtraction.vjoinF, joinTabP_run]

/-- **An optional right factor after it crosses an optional left vacuum, by a machine.** -/
def optCrossP (o₁ o₂ : Program J (Option ℕ) eJ optNB) : Program J (Option ℕ) eJ optNB :=
  ifProgram (gIsSomeP o₁)
    (ifProgram ((emptyTabProgram X).comp (gVLP X (gGetP o₁))) o₂
      (ifProgram (gIsSomeP o₂) (gSomeP ((crossTabP X).comp ((gVLP X (gGetP o₁)).fanout (gVLP X (gGetP o₂))))) o₂))
    o₂

theorem optCrossP_run (o₁ o₂ : Program J (Option ℕ) eJ optNB) (j : J) :
    (optCrossP X o₁ o₂).run j = optCross X (o₁.run j) (o₂.run j) := by
  simp only [optCrossP, ifProgram_run, gIsSomeP_run, gSomeP_run, Program.comp_run, Program.fanout_run,
    gVLP_run, gGetP_run]
  rcases (o₁.run j).eq_none_or_eq_some with h₁ | ⟨ω, h₁⟩
  · simp [h₁, optCross]
  simp only [h₁, Option.isSome_some, ite_true, Option.getD_some, emptyTabP_run]
  by_cases hX : gatherCrossWord X ((routeExtraction X).vacLetter ω) = []
  · simp [hX, optCross, ReplayTable.FoldedExtraction.crossF]
  · have hb : (gatherCrossWord X ((routeExtraction X).vacLetter ω)).isEmpty = false := by
      cases hw : gatherCrossWord X ((routeExtraction X).vacLetter ω) with
      | nil => exact absurd hw hX
      | cons _ _ => rfl
    rw [hb]
    rcases (o₂.run j).eq_none_or_eq_some with h₂ | ⟨ω₂, h₂⟩ <;>
      simp [h₂, optCross, ReplayTable.FoldedExtraction.crossF, hX, crossTabP_run]

/-- The vacuum of an optional bank wire type, by a machine. -/
def vacOptP (o : Program J (Option ℕ) eJ optNB) : Program J (Option ℕ) eJ optNB :=
  ifProgram (gIsSomeP o) (gSomeP (divTwo.comp (divTwo.comp (divTwo.comp (gGetP o))))) o

theorem vacOptP_run (o : Program J (Option ℕ) eJ optNB) (j : J) : (vacOptP o).run j = vacOpt X (o.run j) := by
  simp only [vacOptP, ifProgram_run, gIsSomeP_run, gSomeP_run, Program.comp_run, divTwo_run, gGetP_run]
  rcases (o.run j).eq_none_or_eq_some with h | ⟨b, h⟩
  · simp [h, vacOpt]
  · simp only [h, Option.isSome_some, ite_true, Option.getD_some, vacOpt, Option.map_some, Option.some.injEq]
    show b / 2 / 2 / 2 = b / 4 / 2
    omega

/-- The current of the vacuum of an optional bank wire type, by a machine. -/
def keyOptP (o : Program J (Option ℕ) eJ optNB) : Program J (Option ℕ) eJ optNB :=
  ifProgram (gIsSomeP o) (gSomeP (gVLP X (divTwo.comp (divTwo.comp (divTwo.comp (gGetP o)))))) o

theorem keyOptP_run (o : Program J (Option ℕ) eJ optNB) (j : J) :
    (keyOptP X o).run j = (vacOpt X (o.run j)).map (routeExtraction X).vacLetter := by
  simp only [keyOptP, ifProgram_run, gIsSomeP_run, gSomeP_run, gVLP_run, Program.comp_run, divTwo_run,
    gGetP_run]
  rcases (o.run j).eq_none_or_eq_some with h | ⟨b, h⟩
  · simp [h, vacOpt]
  · simp only [h, Option.isSome_some, ite_true, Option.getD_some, vacOpt, Option.map_some, Option.some.injEq]
    show (routeExtraction X).vacLetter (b / 2 / 2 / 2) = (routeExtraction X).vacLetter (b / 4 / 2)
    congr 1
    omega

/-- The code of an optional number: `0` when absent, one more than it when present. -/
def optCodeP (o : Program J (Option ℕ) eJ optNB) : Program J ℕ eJ NB :=
  ifProgram (gIsSomeP o) (successor.comp (gGetP o)) (natProgram 0)

theorem optCodeP_run (o : Program J (Option ℕ) eJ optNB) (j : J) : (optCodeP o).run j = gatherOptCode (o.run j) := by
  simp only [optCodeP, ifProgram_run, gIsSomeP_run, Program.comp_run, gGetP_run, natProgram_run]
  rcases (o.run j).eq_none_or_eq_some with h | ⟨b, h⟩ <;> simp [h, gatherOptCode, successor_run]

end Opt

/-! ## The four inputs -/

/-- The first of four optional numbers. -/
def quad₁ : Program (Option ℕ × Option ℕ × Option ℕ × Option ℕ) (Option ℕ) quadBits optNB := projectFirst optNB _

/-- The second of four optional numbers. -/
def quad₂ : Program (Option ℕ × Option ℕ × Option ℕ × Option ℕ) (Option ℕ) quadBits optNB :=
  (projectFirst optNB _).comp (projectSecond optNB _)

/-- The third of four optional numbers. -/
def quad₃ : Program (Option ℕ × Option ℕ × Option ℕ × Option ℕ) (Option ℕ) quadBits optNB :=
  (projectFirst optNB optNB).comp ((projectSecond optNB _).comp (projectSecond optNB _))

/-- The fourth of four optional numbers. -/
def quad₄ : Program (Option ℕ × Option ℕ × Option ℕ × Option ℕ) (Option ℕ) quadBits optNB :=
  (projectSecond optNB optNB).comp ((projectSecond optNB _).comp (projectSecond optNB _))

@[simp] theorem quad₁_run (a b c d : Option ℕ) : quad₁.run (a, b, c, d) = a := rfl
@[simp] theorem quad₂_run (a b c d : Option ℕ) : quad₂.run (a, b, c, d) = b := rfl
@[simp] theorem quad₃_run (a b c d : Option ℕ) : quad₃.run (a, b, c, d) = c := rfl
@[simp] theorem quad₄_run (a b c d : Option ℕ) : quad₄.run (a, b, c, d) = d := rfl

/-! ## The gathered bank wires -/

/-- The bank wire type of an optional vacuum of a side. -/
def optBankP {J : Type} {eJ : BitEncoding J} (s : Bool) (o : Program J (Option ℕ) eJ optNB) :
    Program J (Option ℕ) eJ optNB :=
  ifProgram (gIsSomeP o) (gSomeP (bankBlockP (constant eJ BB s) (gGetP o))) o

theorem optBankP_run {J : Type} {eJ : BitEncoding J} (s : Bool) (o : Program J (Option ℕ) eJ optNB) (j : J) :
    (optBankP s o).run j = (o.run j).map (bankBlock s) := by
  simp only [optBankP, ifProgram_run, gIsSomeP_run, gSomeP_run, bankBlockP_run, gGetP_run, constant_run]
  rcases (o.run j).eq_none_or_eq_some with h | ⟨b, h⟩ <;> simp [h]

/-- **The gathered bank wire of the right side, by a machine.** -/
def gatherRP : Program (Option ℕ × Option ℕ × Option ℕ × Option ℕ) (Option ℕ) quadBits optNB :=
  optBankP true (optJoinP X (vacOptP quad₁) (optCrossP X (vacOptP quad₂) (vacOptP quad₃)))

/-- **The gathered bank wire of the left side, by a machine.** -/
def gatherLP : Program (Option ℕ × Option ℕ × Option ℕ × Option ℕ) (Option ℕ) quadBits optNB :=
  optBankP false (optJoinP X (vacOptP quad₂) (vacOptP quad₄))

theorem gatherRP_run (R₁ L₁ R₂ L₂ : Option ℕ) : (gatherRP X).run (R₁, L₁, R₂, L₂) = gatherR X R₁ L₁ R₂ L₂ := by
  simp only [gatherRP, optBankP_run, optJoinP_run, optCrossP_run, vacOptP_run X, quad₁_run, quad₂_run, quad₃_run,
    gatherR, gatherVacR, gatherVac_eq]

theorem gatherLP_run (R₁ L₁ R₂ L₂ : Option ℕ) : (gatherLP X).run (R₁, L₁, R₂, L₂) = gatherL X R₁ L₁ R₂ L₂ := by
  simp only [gatherLP, optBankP_run, optJoinP_run, vacOptP_run X, quad₂_run, quad₄_run, gatherL, gatherVacL,
    gatherVac_eq]

/-! ## The slack of the gathered bank wires -/

/-- A bound on the vacua of currents. -/
def vacBound : ℕ := ((routeLetters X).bankLetterList.map (routeExtraction X).vacuumOf).foldr max
  (routeTableInputs X).hostPassLabel

theorem vacuumOf_le (N : ℕ) : (routeExtraction X).vacuumOf N ≤ vacBound X := by
  have hf : ∀ (l : List ℕ) (b : ℕ), b ≤ l.foldr max b ∧ ∀ x ∈ l, x ≤ l.foldr max b := by
    intro l b
    induction l with
    | nil => simp
    | cons y l ih =>
        refine ⟨le_trans ih.1 (le_max_right _ _), fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact le_max_left _ _
        · exact le_trans (ih.2 x hx) (le_max_right _ _)
  by_cases hN : N ∈ (routeLetters X).bankLetterList
  · exact (hf _ _).2 _ (List.mem_map_of_mem hN)
  · have : (routeExtraction X).vacuumOf N = (routeTableInputs X).hostPassLabel :=
      foldVacuumOf_of_not_mem (routeTableInputs X) hN
    rw [this]
    exact (hf _ _).1

/-- The values an optional result may take: at most the bound of the vacua, or one of the inputs. -/
def FedBy (ins : List (Option ℕ)) (o : Option ℕ) : Prop :=
  ∀ x, o = some x → x ≤ vacBound X ∨ some x ∈ ins

theorem optJoin_fed (o₁ o₂ : Option ℕ) : FedBy X [o₁, o₂] (optJoin X o₁ o₂) := by
  intro x hx
  cases o₁ with
  | none => exact Or.inr (by simp [← hx, optJoin])
  | some ω =>
      cases o₂ with
      | none =>
          simp only [optJoin, ReplayTable.FoldedExtraction.vjoinF] at hx
          exact Or.inr (by simp [hx])
      | some ω₂ =>
          simp only [optJoin, ReplayTable.FoldedExtraction.vjoinF, Option.some.injEq] at hx
          exact Or.inl (hx ▸ vacuumOf_le X _)

theorem optCross_fed (o₁ o₂ : Option ℕ) : FedBy X [o₂] (optCross X o₁ o₂) := by
  intro x hx
  cases o₁ with
  | none => exact Or.inr (by simp [← hx, optCross])
  | some ω =>
      simp only [optCross, ReplayTable.FoldedExtraction.crossF] at hx
      split at hx
      · exact Or.inr (by simp [hx])
      · cases o₂ with
        | none => cases hx
        | some ω₂ =>
            simp only [Option.map_some, Option.some.injEq] at hx
            exact Or.inl (hx ▸ vacuumOf_le X _)

/-- The slack of the gathered bank wires. -/
def gatherSlackR : ℕ := 8 * vacBound X + 6

theorem bankBlock_le_of_fed {s : Bool} {R₁ L₁ R₂ L₂ : Option ℕ} {g : Option ℕ}
    (hg : FedBy X [vacOpt X R₁, vacOpt X L₁, vacOpt X R₂, vacOpt X L₂] g) (x : ℕ) (hx : g.map (bankBlock s) = some x) :
    x ≤ gatherSlackR X ∨ ∃ y, (R₁ = some y ∨ L₁ = some y ∨ R₂ = some y ∨ L₂ = some y) ∧ x ≤ y + gatherSlackR X := by
  obtain ⟨ω, hω, rfl⟩ := Option.map_eq_some_iff.1 hx
  have hb : bankBlock s ω ≤ 8 * ω + 6 := by unfold bankBlock; cases s <;> simp <;> omega
  rcases hg ω hω with h | h
  · left; unfold gatherSlackR; omega
  · right
    have hv : ∀ o : Option ℕ, vacOpt X o = some ω → ∃ y, o = some y ∧ 8 * ω ≤ y := by
      intro o ho
      cases o with
      | none => cases ho
      | some y =>
          simp only [vacOpt, Option.map_some, Option.some.injEq] at ho
          refine ⟨y, rfl, ?_⟩
          rw [← ho]; show 8 * (y / 4 / 2) ≤ y; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h <;> obtain ⟨y, rfl, hy⟩ := hv _ h.symm <;>
      exact ⟨y, by simp, by unfold gatherSlackR; omega⟩

theorem gatherRP_le (R₁ L₁ R₂ L₂ : Option ℕ) (x : ℕ) (hx : (gatherRP X).run (R₁, L₁, R₂, L₂) = some x) :
    x ≤ gatherSlackR X ∨ ∃ y, (R₁ = some y ∨ L₁ = some y ∨ R₂ = some y ∨ L₂ = some y) ∧ x ≤ y + gatherSlackR X := by
  rw [gatherRP_run, gatherR, gatherVacR, gatherVac_eq] at hx
  refine bankBlock_le_of_fed X ?_ x hx
  intro z hz
  rcases optJoin_fed X _ _ z hz with h | h
  · exact Or.inl h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · exact Or.inr (by simp [h])
  rcases optCross_fed X _ _ z h.symm with h' | h'
  · exact Or.inl h'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
  exact Or.inr (by simp [h'])

theorem gatherLP_le (R₁ L₁ R₂ L₂ : Option ℕ) (x : ℕ) (hx : (gatherLP X).run (R₁, L₁, R₂, L₂) = some x) :
    x ≤ gatherSlackR X ∨ ∃ y, (R₁ = some y ∨ L₁ = some y ∨ R₂ = some y ∨ L₂ = some y) ∧ x ≤ y + gatherSlackR X := by
  rw [gatherLP_run, gatherL, gatherVacL, gatherVac_eq] at hx
  refine bankBlock_le_of_fed X ?_ x hx
  intro z hz
  rcases optJoin_fed X _ _ z hz with h | h
  · exact Or.inl h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h <;> exact Or.inr (by simp [h])

/-! ## The label of a gather map -/

/-- The pairing of two numbers read with the input. -/
def pairNP {J : Type} {eJ : BitEncoding J} (x y : Program J ℕ eJ NB) : Program J ℕ eJ NB :=
  natPairProgram.comp (x.fanout y)

/-- **The label of the gather map of four optional bank wire types, by a machine.** -/
def gatherTagP : Program (Option ℕ × Option ℕ × Option ℕ × Option ℕ) ℕ quadBits NB :=
  addP (addP (natProgram (entBase X)) (natMulProgram (natProgram 8)
    (pairNP (pairNP (optCodeP (vacOptP quad₁)) (optCodeP (vacOptP quad₂)))
      (pairNP (optCodeP (vacOptP quad₃)) (optCodeP (vacOptP quad₄)))))) (natProgram 3)

theorem gatherTagP_run (R₁ L₁ R₂ L₂ : Option ℕ) :
    (gatherTagP X).run (R₁, L₁, R₂, L₂) = gatherTag X R₁ L₁ R₂ L₂ := by
  simp only [gatherTagP, addP_run, natMulProgram_run, natProgram_run, pairNP, Program.comp_run,
    Program.fanout_run, natPairProgram_run, optCodeP_run, vacOptP_run X, quad₁_run, quad₂_run, quad₃_run, quad₄_run,
    gatherTag, entGatherTag]

/-! ## The constant of a gather map -/

/-- The currents of the vacua of four optional bank wire types. -/
def gatherKeyOf (R₁ L₁ R₂ L₂ : Option ℕ) : Option ℕ × Option ℕ × Option ℕ × Option ℕ :=
  ((vacOpt X R₁).map (routeExtraction X).vacLetter, (vacOpt X L₁).map (routeExtraction X).vacLetter,
    (vacOpt X R₂).map (routeExtraction X).vacLetter, (vacOpt X L₂).map (routeExtraction X).vacLetter)

/-- **The constant of a gather map depends on the four vacua only through their currents.** -/
theorem gatherConst_alike {R₁ L₁ R₂ L₂ R₁' L₁' R₂' L₂' : Option ℕ}
    (h : gatherKeyOf X R₁ L₁ R₂ L₂ = gatherKeyOf X R₁' L₁' R₂' L₂') :
    gatherConst X R₁ L₁ R₂ L₂ = gatherConst X R₁' L₁' R₂' L₂' := by
  simp only [gatherKeyOf, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold gatherConst gatherScale
  congr 1
  refine vnormScale_alike _ _ ?_
  exact List.Forall₂.cons ⟨rfl, h1⟩ (List.Forall₂.cons ⟨rfl, h2⟩ (List.Forall₂.cons ⟨rfl, h3⟩
    (List.Forall₂.cons ⟨rfl, h4⟩ List.Forall₂.nil)))

/-- The optional currents. -/
def optKeys : List (Option ℕ) := none :: (currentKeys X).map some

/-- The keys of the table of the constants of gather maps. -/
def gatherConstKeys : List (Option ℕ × Option ℕ × Option ℕ × Option ℕ) :=
  (optKeys X).flatMap fun a => (optKeys X).flatMap fun b => (optKeys X).flatMap fun c => (optKeys X).map
    fun d => (a, b, c, d)

theorem mem_optKeys (o : Option ℕ) : (vacOpt X o).map (routeExtraction X).vacLetter ∈ optKeys X := by
  cases o with
  | none => exact List.mem_cons_self
  | some b => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (vacLetter_mem X _))

open Classical in
/-- The index of the constant of a gather map at the currents of its vacua, read off a representative. -/
def gatherConstAt (k : Option ℕ × Option ℕ × Option ℕ × Option ℕ) : ℕ :=
  if h : ∃ p : Option ℕ × Option ℕ × Option ℕ × Option ℕ, gatherKeyOf X p.1 p.2.1 p.2.2.1 p.2.2.2 = k then
    gatherConst X h.choose.1 h.choose.2.1 h.choose.2.2.1 h.choose.2.2.2
  else 0

theorem gatherConstAt_key (R₁ L₁ R₂ L₂ : Option ℕ) :
    gatherConstAt X (gatherKeyOf X R₁ L₁ R₂ L₂) = gatherConst X R₁ L₁ R₂ L₂ := by
  have h : ∃ p : Option ℕ × Option ℕ × Option ℕ × Option ℕ,
      gatherKeyOf X p.1 p.2.1 p.2.2.1 p.2.2.2 = gatherKeyOf X R₁ L₁ R₂ L₂ := ⟨(R₁, L₁, R₂, L₂), rfl⟩
  unfold gatherConstAt
  split_ifs
  exact gatherConst_alike X h.choose_spec

/-- **The index of the constant of a gather map, by a machine.** -/
def gatherConstP : Program (Option ℕ × Option ℕ × Option ℕ × Option ℕ) ℕ quadBits NB :=
  (fixedFiniteValueTableProgram quadBits NB (gatherConstKeys X) (gatherConstAt X) 0).comp
    ((keyOptP X quad₁).fanout ((keyOptP X quad₂).fanout ((keyOptP X quad₃).fanout (keyOptP X quad₄))))

theorem gatherConstP_run (R₁ L₁ R₂ L₂ : Option ℕ) :
    (gatherConstP X).run (R₁, L₁, R₂, L₂) = gatherConst X R₁ L₁ R₂ L₂ := by
  have e : ((keyOptP X quad₁).fanout ((keyOptP X quad₂).fanout ((keyOptP X quad₃).fanout (keyOptP X quad₄)))).run
      (R₁, L₁, R₂, L₂) = gatherKeyOf X R₁ L₁ R₂ L₂ := by
    simp only [Program.fanout_run, keyOptP_run, quad₁_run, quad₂_run, quad₃_run, quad₄_run, gatherKeyOf]
  simp only [gatherConstP, Program.comp_run, e]
  rw [fixedFiniteValueTableProgram_mem _ _ _ _ _ _ ?_, gatherConstAt_key]
  simp only [gatherKeyOf, gatherConstKeys]
  exact List.mem_flatMap.2 ⟨_, mem_optKeys X R₁, List.mem_flatMap.2 ⟨_, mem_optKeys X L₁,
    List.mem_flatMap.2 ⟨_, mem_optKeys X R₂, List.mem_map.2 ⟨_, mem_optKeys X L₂, rfl⟩⟩⟩⟩

/-! ## The wire of a bank wire type -/

/-- **The wire of a bank wire type, by a machine**: the type itself, undualled. -/
def wireP : Program ℕ (ℕ × Bool) NB (prodBitEncoding NB BB) := (Program.identity NB).fanout (constant NB BB false)

theorem wireP_run (r b : ℕ) : wireP.run b = (recordKit X r).wire b := rfl

end Route

end SymPlGH.Paper.Section14RecordKit
