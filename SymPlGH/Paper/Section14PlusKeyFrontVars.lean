module

public import SymPlGH.Paper.Section14PlusKeyDiscZNames

/-!
# The front numbers of the keys at the label coordinates of their fronts (proof of Lemma 14.36)

The front numbers of a key are the labels of the text at reader coordinates of the closed expression, one coordinate
`j_k` for every letter of the front (the front variables of the entry): at a coordinate of a variable of the text the
label named by the tuple, at every other reader the name of its run (`plusRootPres`). Read as slots of the letters of
the front (`plusFrontVarNums`), they are numbers of runs (`PlusReadsNamed`) when the reader at `j_k` is the typed letter
of the `k`-th letter of the front at its lift (`plusReadsNamed_frontVars`): at a variable of the text its global slot is
the label of the start of the variable (Lemmas 13.27, 14.32), at a hidden reader the name of its run (Lemma 14.47).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Decorations
open Matrix SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

section Generic

variable {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)} {words : List GroupWordNode}
  {dflt : (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts) →
    Fin (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (plusX X R ex) ws hE words).code s))}

/-- The twists of the occurrences of the text. -/
local notation "𝐎𝐓" => plusOccTwist (plusX X R ex) ws hE
/-- The sort permutations of the twists of the occurrences. -/
local notation "𝐏𝐈" => fun g => plusPi X R ex (plusOccTwist (plusX X R ex) ws hE g)
/-- The permitted lists of the occurrences. -/
local notation "𝐆𝐆" => occPermitted (𝐓𝐋𝐔) (plusX X R ex) ws (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws) hE
  (plusML X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)

variable (ws hE) in
/-- **The number at a reader coordinate read as a slot of a letter**: the slot of the label prescribed at the
coordinate (the label named by the tuple at a variable of the text, the name of its run at a hidden reader), the first
slot without one. -/
def plusPresNum (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex))) (z : 𝒵) (j : ℕ)
    (a : Fin (plusRD X R ex).letters) : Fin ((𝐫𝐝) a) :=
  ((plusRootPres ws hE hid z j).map (decSlot (plusRD_readerCount_pos X R ex) a)).getD
    ⟨0, plusRD_readerCount_pos X R ex a⟩

set_option maxHeartbeats 4000000 in
/-- **The number at a reader coordinate is the number of a run** (Lemmas 13.27, 14.32, 14.47): when the reader at the
coordinate `j` is the typed letter of `a` at the lift `l`, the global slot of the slot of `a` at `j` is, on `Inv`, a free
label of a fixed word at a fixed start or slot. -/
theorem plusPresNum_named (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex)))
    (hh : PlusHiddenNamed ws hE words dflt hid) {j : ℕ} (hj : j < Expr.arity E) (a : Fin (plusRD X R ex).letters)
    (l : Equiv.Perm (ClassVariant D DL DR C)) (hk : (𝐓𝐋𝐔).kindAt 1 E j = .reader ((𝐓𝐋𝐔).lo l a)) :
    ∃ (W : FreeGroup ℕ) (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts ⊕
        ((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).Slot),
      ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
        (plusTDatum X R ex).globalSlot ⟨(plusTDatum X R ex).letterSort ((𝐓𝐋𝐔).lo l a),
          (plusTDatum X R ex).readerSlot ((𝐓𝐋𝐔).lo l a) (Fin.cast ((𝐡𝐫) l a).symm (plusPresNum ws hE hid z j a))⟩ =
          (plusLayout (le_refl _) (plusX X R ex) ws hE words).freeLabel W s dflt z := by
  by_cases hjp : j ∈ ps
  · obtain ⟨j', hj'⟩ := List.mem_iff_get.mp hjp
    have hk' : (𝐓𝐋𝐔).kindAt 1 E (ps.getD j' 0) = .reader ((𝐓𝐋𝐔).lo l a) := by
      rw [List.getD_eq_getElem _ _ j'.isLt, ← List.get_eq_getElem, hj']
      exact hk
    obtain ⟨rv, hrv⟩ := textStarts_liftLeaf (𝐓𝐋𝐔) (plusX X R ex) ws hE (textLabelCode (plusTDatum X R ex)) (le_refl _)
      Finset.univ (plusTau X R ex) (𝐎𝐓) (𝐏𝐈) (fun g y => plusPi_spec X R ex _ y)
      (fun _ _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) (𝐆𝐆) (fun _ => Finset.mem_univ _) words dflt
      (plusInv (le_refl _) (plusX X R ex) ws hE words) (plusCodes ws hE) (fun z hz => plusCodes_names hz)
      (fun z hz => hz) j'.val j'.isLt _ hk'
    refine ⟨1, .inl rv, fun z hz => ?_⟩
    obtain ⟨is, hval, hst⟩ := hrv z hz
    have hv : (plusCodes ws hE z j').val = is.val := by
      rw [List.getElem?_ofFn] at hval
      simpa using hval
    unfold LiftedLetters.textStart at hst
    unfold TwistLayout.freeLabel
    rw [map_one, Equiv.Perm.one_apply, RecordDatum.sortFrame_label]
    erw [hst]
    apply Fin.ext
    change ((plusTDatum X R ex).globalSlot _).val = ((plusTDatum X R ex).globalSlot _).val
    congr 3
    apply Fin.ext
    change (((plusRootPres ws hE hid z j).map (decSlot (plusRD_readerCount_pos X R ex) a)).getD
      ⟨0, plusRD_readerCount_pos X R ex a⟩).val = is.val
    rw [← hj', plusRootPres_sel hid z j']
    have hlt : (plusCodes ws hE z j').val < (plusRD X R ex).readerCount a := by
      rw [hv, ← (𝐡𝐫) l a]
      exact is.isLt
    simp only [Option.map_some, Option.getD_some, decSlot, hlt, dite_true]
    exact hv
  · obtain ⟨W', s, hs⟩ := hh j hj hjp _ hk
    refine ⟨W', s, fun z hz => ?_⟩
    obtain ⟨i, hi, hg⟩ := hs z hz
    rw [← hg]
    have hpres := plusRootPres_hidden (ws := ws) (hE := hE) hid z (by rwa [exists_get_iff_mem]) hk
    congr 3
    apply Fin.ext
    change (((plusRootPres ws hE hid z j).map (decSlot (plusRD_readerCount_pos X R ex) a)).getD
      ⟨0, plusRD_readerCount_pos X R ex a⟩).val = i.val
    rw [hpres]
    have hlt : (hid z j).val < (plusRD X R ex).readerCount a := by
      rw [hi, ← (𝐡𝐫) l a]
      exact i.isLt
    simp only [Option.map_some, Option.getD_some, decSlot, hlt, dite_true]
    exact hi

end Generic

/-! ## The front numbers of a key at its front variables -/

section Keys

variable (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)

variable {words : List GroupWordNode}

/-- **The front numbers at front variables**: at the position `m` of the front the number at the label coordinate
`fv[m]` of the closed expression (`plusPresNum`). -/
def plusFrontVarNums (r₀ : Record) (t : PlusClosedText X Cp r₀)
    (hid : PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃)) (fv : List ℕ) :
    PlusTextTuple X r₀ t → ℕ → ∀ a, Fin ((𝐫𝐝) a) :=
  fun z m a => plusPresNum (runWs X Cp r₀) t.hE hid z (fv.getD m 0) a

/-- **The readers at the front variables are the letters of the front** at their lifts: at the position `m` of a front
`ls` at the right lift `ρ`, the label coordinate `fv[m]` of the closed expression is a reader of the typed letter of
`ls[m]` at its lift. -/
def PlusFrontVarsKinds (r₀ : Record) (t : PlusClosedText X Cp r₀) (ρ : Equiv.Perm 𝐕) :
    List (Fin (𝐔).letters) → List ℕ → Prop
  | [], _ => True
  | b :: w, fv => fv.getD 0 0 < Expr.arity t.E ∧
      (𝐓𝐋𝐔).kindAt 1 t.E (fv.getD 0 0) = .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [b] (leftLift (𝐓𝐋𝐔).σ w ρ)) b) ∧
      PlusFrontVarsKinds r₀ t ρ w fv.tail

set_option maxHeartbeats 4000000 in
/-- **The front numbers at the front variables are numbers of runs** (Lemmas 13.27, 14.32, 14.47; `PlusReadsNamed`),
when the readers at the front variables are the letters of the front at their lifts and the names of the runs at the
hidden readers are names of runs. -/
theorem plusReadsNamed_frontVars (r₀ : Record) (t : PlusClosedText X Cp r₀)
    (hid : PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃))
    (dflt : (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).code s)))
    (hh : PlusHiddenNamed (runWs X Cp r₀) t.hE words dflt hid) (ρ : Equiv.Perm 𝐕) :
    ∀ (ls : List (Fin (𝐔).letters)) (fv : List ℕ), PlusFrontVarsKinds X r₀ t ρ ls fv →
      PlusReadsNamed r₀ t dflt ρ ls (plusFrontVarNums X r₀ t hid fv)
  | [], _, _ => trivial
  | b :: w, fv, ⟨hj, hk, hrest⟩ => by
      refine ⟨plusPresNum_named hid hh hj b _ hk, ?_⟩
      have e : (fun z k => plusFrontVarNums X r₀ t hid fv z (k + 1)) = plusFrontVarNums X r₀ t hid fv.tail := by
        funext z k a
        unfold plusFrontVarNums
        cases fv <;> simp
      rw [e]
      exact plusReadsNamed_frontVars r₀ t hid dflt hh ρ w fv.tail hrest

local notation "𝐌" => plusML X (routeTyping X) (concExtra X)

set_option maxHeartbeats 4000000 in
/-- **The facts of the disc of every key of the list of the fold, with its front numbers at its front variables**
(Lemma 14.36, with Lemmas 13.17, 14.43, 14.47, 14.50, 14.55): as `plusKeyDiscZ_facts_of_list`, the front numbers of a
key `k` being the numbers at its front variables `fv k`, whose readers are the letters of the front of its disc at
their lifts. -/
theorem plusKeyDiscZ_facts_frontVars
    (fv : (r₀ : Record) → PlusClosedText X Cp r₀ → PlusDiscKey X → List ℕ)
    (dfl : (r₀ : Record) → (t : PlusClosedText X Cp r₀) →
      (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts) →
        Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
          ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).code s)))
    (r₀ : Record) (t : PlusClosedText X Cp r₀) {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature) {kit : RecordKit}
    {i : ℕ} (hi : i < r₀.exprs.length) (hwt : r₀.WellTyped kit) (hwo : (concreteCat X).WiresOld)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hΔ : (Record.partsAt (concreteCat X) leg kit r₀ i).disc = some Δ)
    (hv : Δ.Valid (plusKinds (concreteCat X) r₀.program))
    (hf : ∀ a ∈ Δ.front (plusKinds (concreteCat X) r₀.program), a.1 ∈ (concreteCat X).oldNames)
    (hdΔ : PartsDen (concreteCat X) r₀.program (Δ.term (plusKinds (concreteCat X) r₀.program)))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀)
      (flatten (concreteCat X) r₀.program (Δ.term (plusKinds (concreteCat X) r₀.program))) = some (⟨[], [], t.E⟩, t.ps))
    {N : ℕ} (hN : ∀ e ∈ Δ.family, e.1.port.length ≤ N) {k : PlusDiscKey X}
    (hk : k ∈ plusDiscList Δ (readCapLeaf fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
      (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (plusKinds (concreteCat X) r₀.program)))))
    (hkinds : PlusFrontVarsKinds X r₀ t k.2.2.1
      ((k.1.front (plusKinds (concreteCat X) r₀.program)).map (plusX X (routeTyping X) (concExtra X)).letterOf)
      (fv r₀ t k)) :
    (∃ d : PlusDiscAtData X r₀ t, d.Valid (plusRouteHid X r₀ t) k) ∧
      (plusKeyDiscZ X (plusRouteHid X) (fun r₀ t k => plusFrontVarNums X r₀ t (plusRouteHid X r₀ t) (fv r₀ t k))
        dfl r₀ t k (words := words)).Facts N := by
  refine plusKeyDiscZ_facts_of_list X _ dfl r₀ t h leg hi hwt hwo hΔ hv hf hdΔ hR hN hk
    (fun d hd => ?_)
  obtain ⟨δ, p, ω⟩ := k
  have hfam := mem_family_of_mem_plusDiscList hk
  obtain ⟨hsub, hvδ⟩ := Disc.family_sub (plusKinds (concreteCat X) r₀.program) Δ hv _ hfam
  have hdδ := partsDen_at_sub hdΔ hsub
  rw [(plusKey_port_front X (plusRouteHid X r₀ t) h hdδ hvδ d hd).2]
  exact plusReadsNamed_frontVars X r₀ t (plusRouteHid X r₀ t) (dfl r₀ t) (plusRouteHid_named X r₀ t (dfl r₀ t)) ω.1
    _ _ hkinds

end Keys

end SymPlGH.Paper.Section14Record
