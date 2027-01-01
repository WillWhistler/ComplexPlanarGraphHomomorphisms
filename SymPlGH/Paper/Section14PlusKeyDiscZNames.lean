module

public import SymPlGH.Paper.Section14PlusKeyDiscZ

/-!
# The numbers of the runs at the front of a disc, from the names of the runs (proof of Lemma 14.36)

The numbers at which a disc is read are the numbers that the runs carry at its front (Section 14.10). A run carries one
name (Step 9), the free label of a fixed word of the lists of the leaves at a start or slot (Lemma 14.47). From the names
of the runs at the positions of a front we choose the numbers: at each position the reader slot of the typed letter whose
global slot is the name (`plusNumOfName`, `plusFrontNums`). When the names lie in the sorts of the letters on `Inv`
(`PlusNamesInSorts`), the chosen numbers are numbers of runs (`plusReadsNamed_frontNums`), the hypothesis of the facts
of the disc of a key with its front numbers at the tuples.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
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
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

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
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth



/-! ## The numbers of the runs at a front, from their names -/

variable {words : List GroupWordNode}

variable {X} in
/-- **The number of a letter at a lift carrying a name at a tuple**: a reader slot of the typed letter whose global slot
is the free label of the name (a free word of the lists of the leaves at a start or slot), the first slot when there is
none. -/
def plusNumOfName {r₀ : Record} {t : PlusClosedText X Cp r₀}
    (dflt : (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).code s)))
    (l : Equiv.Perm 𝐕) (a : Fin (𝐔).letters) (nm : FreeGroup ℕ × (Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts ⊕ ((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _)
    Finset.univ).Slot)) (z : PlusTextTuple X r₀ t) : Fin (𝐫𝐝 a) :=
  if h : ∃ i : Fin (𝐫𝐝 a), (𝐓𝐃).globalSlot ⟨(𝐓𝐃).letterSort ((𝐓𝐋𝐔).lo l a),
      (𝐓𝐃).readerSlot ((𝐓𝐋𝐔).lo l a) (Fin.cast ((𝐡𝐫) l a).symm i)⟩ = (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).freeLabel nm.1 nm.2 dflt z
  then h.choose else ⟨0, plusRD_readerCount_pos X (routeTyping X) (concExtra X) a⟩

variable {X} in
/-- **The numbers of the runs at a front of letters `ls`, at a right lift, from the names of their runs**: at the
position `k` the number of the letter at its lift carrying the name `nm k`. -/
def plusFrontNums {r₀ : Record} {t : PlusClosedText X Cp r₀}
    (dflt : (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).code s)))
    (ρ : Equiv.Perm 𝐕) : List (Fin (𝐔).letters) → (ℕ → FreeGroup ℕ × (Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts ⊕ ((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _)
    Finset.univ).Slot)) → PlusTextTuple X r₀ t → ℕ → ∀ a, Fin (𝐫𝐝 a)
  | [], _, _ => fun _ a => ⟨0, plusRD_readerCount_pos X (routeTyping X) (concExtra X) a⟩
  | b :: w, nm, z => fun k a =>
      if k = 0 then plusNumOfName dflt (leftLift (𝐓𝐋𝐔).σ [b] (leftLift (𝐓𝐋𝐔).σ w ρ)) a (nm 0) z
      else plusFrontNums dflt ρ w (fun k => nm (k + 1)) z (k - 1) a

variable {X} in
/-- **The names of the runs at a front lie in the sorts of its letters** on `Inv`: at every position the free label of
the name is a global slot of the typed letter at its lift. -/
def PlusNamesInSorts {r₀ : Record} {t : PlusClosedText X Cp r₀}
    (dflt : (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).code s)))
    (ρ : Equiv.Perm 𝐕) : List (Fin (𝐔).letters) → (ℕ → FreeGroup ℕ × (Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts ⊕ ((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _)
    Finset.univ).Slot)) → Prop
  | [], _ => True
  | b :: w, nm =>
      (∀ z, plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words z →
        ∃ i : Fin (𝐫𝐝 b), (𝐓𝐃).globalSlot ⟨(𝐓𝐃).letterSort ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [b] (leftLift (𝐓𝐋𝐔).σ w ρ)) b),
          (𝐓𝐃).readerSlot ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [b] (leftLift (𝐓𝐋𝐔).σ w ρ)) b)
            (Fin.cast ((𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [b] (leftLift (𝐓𝐋𝐔).σ w ρ)) b).symm i)⟩ =
          (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).freeLabel (nm 0).1 (nm 0).2 dflt z) ∧
      PlusNamesInSorts dflt ρ w (fun k => nm (k + 1))

/-- **The numbers of the runs chosen from their names are numbers of runs** (`PlusReadsNamed`), when the names lie in
the sorts of the letters. -/
theorem plusReadsNamed_frontNums {r₀ : Record} {t : PlusClosedText X Cp r₀}
    (dflt : (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).code s)))
    (ρ : Equiv.Perm 𝐕) :
    ∀ (ls : List (Fin (𝐔).letters)) (nm : ℕ → FreeGroup ℕ × (Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts ⊕ ((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _)
    Finset.univ).Slot)),
      PlusNamesInSorts dflt ρ ls nm → PlusReadsNamed r₀ t dflt ρ ls (plusFrontNums dflt ρ ls nm)
  | [], _, _ => trivial
  | b :: w, nm, h => by
      refine ⟨⟨(nm 0).1, (nm 0).2, fun z hz => ?_⟩, ?_⟩
      · have e : plusFrontNums dflt ρ (b :: w) nm z 0 b =
            plusNumOfName dflt (leftLift (𝐓𝐋𝐔).σ [b] (leftLift (𝐓𝐋𝐔).σ w ρ)) b (nm 0) z := by
          simp [plusFrontNums]
        rw [e]
        unfold plusNumOfName
        rw [dif_pos (h.1 z hz)]
        exact (h.1 z hz).choose_spec
      · have e : (fun z k => plusFrontNums dflt ρ (b :: w) nm z (k + 1)) =
            plusFrontNums dflt ρ w (fun k => nm (k + 1)) := by
          funext z k a
          simp [plusFrontNums]
        rw [e]
        exact plusReadsNamed_frontNums dflt ρ w _ h.2

end SymPlGH.Paper.Section14Record
