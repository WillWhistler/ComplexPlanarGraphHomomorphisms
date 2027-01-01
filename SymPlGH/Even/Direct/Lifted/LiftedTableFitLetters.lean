module

public import SymPlGH.Even.Direct.Lifted.LiftedTableFit
public import SymPlGH.Even.Direct.LetterFitElim
public import SymPlGH.Even.Direct.NodeDecoMembers

/-!
# The fit of the tables of list `1` from the letters read by their entries

Lemmas 14.34 and 14.37, read at the lifts.

The members of the creators of a table of list `1` are those of its target segments (`CreatorsAt`). When at every such
table, under these members, the letters of the value are the letters read by its entry (`LettersRead`), and its entry
exists, a reader reading one letter per letter of the value reads as many letters as the table has turn slots: so the
tables of list `1` of a recipe fit at every lift (`atAtomsL_tableFitL_of_lettersRead`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section FitLetters

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (mem : ℕ × Bool × Bool × ℕ → AccTerm) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)) (P : DecoProgram)
  (mr : MemberReading R₀ RT) (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT) (ev : AccTerm → mr.M)

/-- **The members of the creator of a table of list `1` are those of its target segments.** -/
theorem cw_coupon_of_creatorsAt {l s t offW offV : ℕ} (hL : NT.listOne l = true)
    (hC : CreatorsAt NT ws ra cutsAt segs mem cw cv (.coupon l s t) offW offV) :
    cw (offW + inWords NT ws l (ra s) (ra t)) = (segs (ra t)).map mem := by
  have hn := one_le_wordCount_tableExpr (NT := NT) (ws := ws) (l := l) (s := ra s) (t := ra t)
  have hw : wordCount (recipeC NT ws ra cutsAt (.coupon l s t)) =
      inWords NT ws l (ra s) (ra t) + wordCount (tableExpr NT ws l (ra s) (ra t)) :=
    wordCount_couponExpr_listOne hL
  have e := hC.1 (offW + inWords NT ws l (ra s) (ra t)) (by omega) (by omega)
  simp only [cwAt, hL, and_self, ite_true] at e
  exact e

/-- **The creators of the arms of a recipe.** -/
theorem creatorsAt_arms {f g : Recipe} {offW offV : ℕ} :
    (CreatorsAt NT ws ra cutsAt segs mem cw cv (.comp f g) offW offV →
      CreatorsAt NT ws ra cutsAt segs mem cw cv f offW offV ∧
        CreatorsAt NT ws ra cutsAt segs mem cw cv g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (offV + nVars (recipeC NT ws ra cutsAt f))) ∧
    (CreatorsAt NT ws ra cutsAt segs mem cw cv (.tensor f g) offW offV →
      CreatorsAt NT ws ra cutsAt segs mem cw cv f offW offV ∧
        CreatorsAt NT ws ra cutsAt segs mem cw cv g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (offV + nVars (recipeC NT ws ra cutsAt f))) :=
  ⟨creatorsAt_comp, creatorsAt_tensor⟩

/-- **The tables of list `1` of a recipe fit at every lift from the letters read by their entries**
(Lemmas 14.34 and 14.37):
with its creators, when every table of list `1` has an entry and, under the members of its target segments, a value
carrying the letters read by the entry, and the reader reads one letter per letter of the value. -/
theorem atAtomsL_tableFitL_of_lettersRead
    (hwv : ∀ (ρ : H) l (s t : ℕ × Bool) (σ : DecoSel R₀ mr.M),
      (wv ρ (.table l s t) σ).length = (decoSelLetters X.letterOf P σ).length)
    (r : Recipe)
    (hent : ∀ c ∈ recipeTriples r, NT.listOne c.1 = true →
      ∃ e, X.table c.1 (portWordAt ws (ra c.2.1, false)) (portWordAt ws (ra c.2.2, false)) = some e)
    (hlr : ∀ c ∈ recipeTriples r, NT.listOne c.1 = true → ∀ msIn : List AccTerm,
      LettersRead X ws P (.table c.1 (ra c.2.1, false) (ra c.2.2, false))
        ((tabV c.1 (ra c.2.1) (ra c.2.2) msIn ((segs (ra c.2.2)).map mem)).getD (.lit [])))
    (ρ : H) (offW offV : ℕ) (ms : List AccTerm) (hC : CreatorsAt NT ws ra cutsAt segs mem cw cv r offW offV) :
    AtAtomsL outP NT ws ra cutsAt segs cw cv
      (TableFitL (X := X) (ws := ws) (letterCup := letterCup) (NT := NT) (ra := ra) (cw := cw) (tabV := tabV)
        (wv := wv) (ev := ev)) ρ r offW offV ms := by
  refine atAtomsL_of_inv outP NT ws ra cutsAt segs cw cv _
    (fun _ r offW offV _ => CreatorsAt NT ws ra cutsAt segs mem cw cv r offW offV ∧
      (∀ c ∈ recipeTriples r, NT.listOne c.1 = true →
        ∃ e, X.table c.1 (portWordAt ws (ra c.2.1, false)) (portWordAt ws (ra c.2.2, false)) = some e) ∧
      ∀ c ∈ recipeTriples r, NT.listOne c.1 = true → ∀ msIn : List AccTerm,
        LettersRead X ws P (.table c.1 (ra c.2.1, false) (ra c.2.2, false))
          ((tabV c.1 (ra c.2.1) (ra c.2.2) msIn ((segs (ra c.2.2)).map mem)).getD (.lit [])))
    (fun _ f g _ _ _ h => ⟨⟨((creatorsAt_arms ws NT ra cutsAt segs mem cw cv).1 h.1).1,
        fun c hc => h.2.1 c (by simp [recipeTriples, hc]), fun c hc => h.2.2 c (by simp [recipeTriples, hc])⟩,
      ⟨((creatorsAt_arms ws NT ra cutsAt segs mem cw cv).1 h.1).2,
        fun c hc => h.2.1 c (by simp [recipeTriples, hc]), fun c hc => h.2.2 c (by simp [recipeTriples, hc])⟩⟩)
    (fun _ f g _ _ _ h => ⟨⟨((creatorsAt_arms ws NT ra cutsAt segs mem cw cv).2 h.1).1,
        fun c hc => h.2.1 c (by simp [recipeTriples, hc]), fun c hc => h.2.2 c (by simp [recipeTriples, hc])⟩,
      ⟨((creatorsAt_arms ws NT ra cutsAt segs mem cw cv).2 h.1).2,
        fun c hc => h.2.1 c (by simp [recipeTriples, hc]), fun c hc => h.2.2 c (by simp [recipeTriples, hc])⟩⟩)
    ?_ ρ r offW offV ms ⟨hC, hent, hlr⟩
  rintro ρ r offW offV ms - - ⟨hC', hent', hlr'⟩ l s t rfl hL
  have hmem : (l, s, t) ∈ recipeTriples (.coupon l s t) := by simp [recipeTriples]
  obtain ⟨e, he⟩ := hent' _ hmem hL
  have hlet := hlr' _ hmem hL ms ⟨_, _, e⟩ [] (by simp only [CExpr.expandVars, he, Option.map_some])
  show (wv ρ _ _).length = _
  rw [hwv, decoSelLetters_map, cw_coupon_of_creatorsAt ws NT ra cutsAt segs mem cw cv hL hC']
  simp only at hlet
  rw [hlet, length_readLetters]
  simp only [turnCoords, he]

end FitLetters

end SymPlGH.Record.Direct
