module

public import SymPlGH.Paper.Section14PlusStringVisible
public import SymPlGH.Paper.Section14PlusStringWords
public import SymPlGH.Paper.Section14PlusStringLetters
public import SymPlGH.Paper.Section14PlusWordClassPreserved
public import SymPlGH.Even.Direct.Route.RouteDualLines

/-!
# The data of the strings of `D⁺` at its visible classes (proof of Lemma 14.36)

At the expansion `D⁺` the data of the strings are read at the visible classes of `D⁺` (`plusVisibleClasses`, on the
pairs of a lift and a block): `plusStringReach`, with the matchings of its nodes `plusStringMatch` (`visMatch` at the
kit of the loops of `D⁺`). The summands, the stations, the classes, the representatives, the offsets and the matchings
of the letters depend on the datum alone, not on the input. The duals of the line letters of `D⁺` have the transposed
lines (`plusML_dualLines`), so the reversed word of the duals of a word has the inverse matching.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Decorations
  SymPlGH.Paper.MovingNames

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
local notation "𝐓𝐋" => routeLifted (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
local notation "𝐊" => routeLoopCaps (plusTD X R ex) (plusCore X R ex) 𝐟 𝐜 (routePerm X) (plusTD_laws X R ex)
  (plusTwist X R ex) (plusDI_mate X) (plusDI_hA1 X R ex) (plusDI_hf₀ X R ex) (plusDI_hf X R ex)

/-- **The duals of the line letters of `D⁺` have the transposed lines** (Lemma 14.33), from the snake identities of its
genuine cups and caps. -/
theorem plusML_dualLines : (plusML X R ex).DualLines :=
  routeDualLines (plusTD X R ex) (plusTD_rangeSection X R ex) (routeLetters X).conj_emb (plusTD_laws X R ex)
    (plusWL X R ex) (plusTD_readerCount_posT X R ex) (plusML_row X R ex)

variable (Dg : RibbonDiagram) {m : ℕ} {G Nm : Type*} [Group G] [SMul G Nm] (c₀ : Fin (plusML X R ex).blocks)
  (lv : (Fin m → Fin (plusTDatum X R ex).slotWidth) → ℕ → G)
  (nu : ℕ → (Fin m → Fin (plusTDatum X R ex).slotWidth) → Nm) (letterOf : ℕ → Fin (2 * (routeKeyData X R).names.length))
  (hx : ∀ Y l, (plusML X R ex).isLine ((𝐓𝐋).lo l (letterOf Y)))
  (slotOf : ∀ Y, Nm → ∀ l, Fin ((plusTDatum X R ex).readerCount ((𝐓𝐋).lo l (letterOf Y))))

/-- **The data of the strings of `D⁺` at its visible classes**: the pairs of a lift and a block, the visible classes
of `D⁺`, the offsets moved by the permutations of the nodes, the letters matched on the pairs at the slots of their
names. -/
abbrev plusStringReach :=
  visReach (𝐊) (𝐫𝐝) (𝐡𝐫) (plusML X R ex) (plusDI_hA X R ex) (plusDI_hT X R ex) (plusDI_hL X R ex) Dg c₀ lv nu letterOf
    hx slotOf

/-- **The classes of the data of the strings of `D⁺` are its visible classes.** -/
theorem plusStringReach_cls (p : Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X R ex).blocks) :
    (plusStringReach X R ex Dg c₀ lv nu letterOf hx slotOf).cls p = (plusVisibleClasses X R ex).classOf p.1 p.2 :=
  rfl

/-- **The matchings of the nodes of the strings of `D⁺`** (Lemmas 14.22 and 14.48). -/
def plusStringMatch : (plusStringReach X R ex Dg c₀ lv nu letterOf hx slotOf).StringMatch :=
  visMatch (𝐊) (𝐫𝐝) (𝐡𝐫) (plusML X R ex) (plusDI_hA X R ex) (plusDI_hT X R ex) (plusDI_hL X R ex) Dg c₀ lv nu letterOf
    hx slotOf

/-- A typed letter of `D⁺` and its dual have one number of readers. -/
theorem plusStr_readerCount_dual (a : Fin (plusTDatum X R ex).letters) :
    (plusTDatum X R ex).readerCount ((plusTDatum X R ex).dual a) = (plusTDatum X R ex).readerCount a :=
  congrArg (plusTDatum X R ex).slots ((plusTD X R ex).letterSort_dual a).symm

/-- **The dual of an untyped letter of `D⁺` has the inverse permutation.** -/
theorem plus_sigma_dual (a : Fin (2 * (routeKeyData X R).names.length)) : (𝐓𝐋).σ (dualAt a) = ((𝐓𝐋).σ a)⁻¹ :=
  (eq_inv_of_mul_eq_one_right ((plusDI_hL X R ex).sigma_dual a))

/-- **The typed dual letter after a letter of `D⁺` is the dual of the typed letter.** -/
theorem plus_lo_dual (l : Equiv.Perm (ClassVariant D DL DR C)) (a : Fin (2 * (routeKeyData X R).names.length)) :
    (𝐓𝐋).lo ((𝐓𝐋).σ a * l) (dualAt a) = (plusTDatum X R ex).dual ((𝐓𝐋).lo l a) :=
  (routeLifted_dual (plusTD X R ex) (routePerm X) (plusDI_mate X) l a).symm

variable {X R ex} in
/-- **The sets of the classes reached by the strings of `D⁺` are preserved** (the proof of Lemma 14.36, 'the sets
are preserved'): at a node `Y` with the names `a ∘ ν_Y`, standing with its right end at a reached pair `(ς, c)`, the
set of the points of `Inv` at which the node reaches the class `cl` is preserved by `φ`, when `Inv` is, and the code of
the selected word of the node at a point of `Inv` is a map `g` commuting with `φ` on `Inv` (`hgdef`, `hg`, by (ML3)
and (ML4)). The set is the set of the codes at which the untyped word of the node carries the station into `cl`, read
at `g` (`plusWordClassTest_preserved`, `leftOf_selOf`, `selOf_letters`). -/
theorem plusStringSet_preserved (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : PlusTDCouponsMemT X R ex) (Inv : (Fin m → Fin (plusTDatum X R ex).slotWidth) → Prop)
    (hInv : PreservesRelation (plusDI_op X R ex Cp finite hcoupon) Inv) (Y : ℕ) (a : G)
    (ς : Equiv.Perm (ClassVariant D DL DR C)) (cc : Fin (plusML X R ex).blocks)
    (hω : (𝐓𝐋).Reached (plusML X R ex) ς cc) (cl : Fin (plusVisibleClasses X R ex).classes)
    (g : (Fin m → Fin (plusTDatum X R ex).slotWidth) →
      Fin ((𝐓𝐋).word (plusNodeWord Dg letterOf dualAt Y) (leftLift (𝐓𝐋).σ (plusNodeWord Dg letterOf dualAt Y) ς)).length →
        Fin (plusTDatum X R ex).slotWidth)
    (hg : ∀ z₁ z₂ z₃, Inv z₁ → Inv z₂ → Inv z₃ →
      g (fun i => plusDI_op X R ex Cp finite hcoupon (z₁ i) (z₂ i) (z₃ i)) =
        fun j => plusDI_op X R ex Cp finite hcoupon (g z₁ j) (g z₂ j) (g z₃ j))
    (hgdef : ∀ z, Inv z → ∃ pos, stringSelOf Dg lv nu letterOf slotOf (plusStr_readerCount_dual X R ex) Y a z ς =
      selectedAt ((𝐓𝐋).word (plusNodeWord Dg letterOf dualAt Y) (leftLift (𝐓𝐋).σ (plusNodeWord Dg letterOf dualAt Y) ς)) pos ∧
      g z = posCode (le_refl _) ((𝐓𝐋).word (plusNodeWord Dg letterOf dualAt Y)
        (leftLift (𝐓𝐋).σ (plusNodeWord Dg letterOf dualAt Y) ς)) pos) :
    PreservesRelation (plusDI_op X R ex Cp finite hcoupon)
      ((plusStringReach X R ex Dg c₀ lv nu letterOf hx slotOf).stringSet Inv Y a ς (ς, cc) (some cl)) := by
  classical
  obtain ⟨U, posU, hl, hU, hUc⟩ := hω
  have hlines : ∀ z, ∀ x ∈ (stringSelOf Dg lv nu letterOf slotOf (plusStr_readerCount_dual X R ex) Y a z ς).map
      Sigma.fst, (plusML X R ex).isLine x := fun z x hx' => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx'
    exact (leftOf_selOf (𝐊) (𝐫𝐝) (𝐡𝐫) (plusML X R ex) (plusDI_hA X R ex) (plusDI_hT X R ex) (hL := plusDI_hL X R ex)
      Dg c₀ lv nu letterOf hx slotOf (plusStr_readerCount_dual X R ex) (plusML_dualLines X R ex)
      (plusML_isLine_dual X R ex) Y a z ς ς cc).1 s hs
  have hletters : ∀ z, (stringSelOf Dg lv nu letterOf slotOf (plusStr_readerCount_dual X R ex) Y a z ς).map Sigma.fst =
      (𝐓𝐋).word (plusNodeWord Dg letterOf dualAt Y) (leftLift (𝐓𝐋).σ (plusNodeWord Dg letterOf dualAt Y) ς) := fun z =>
    selOf_letters (dualL := dualAt) (plus_sigma_dual X R ex) (plus_lo_dual X R ex) lv nu slotOf
      (plusStr_readerCount_dual X R ex) Y a z ς
  obtain ⟨z₀, -⟩ : ∃ z₀ : Fin m → Fin (plusTDatum X R ex).slotWidth, True := ⟨fun _ => ⟨0, by
    have := plusTD_slotWidth_pos X R ex; omega⟩, trivial⟩
  have hW : ∀ x ∈ (𝐓𝐋).word (plusNodeWord Dg letterOf dualAt Y) (leftLift (𝐓𝐋).σ (plusNodeWord Dg letterOf dualAt Y) ς),
      (plusML X R ex).isLine x := by
    intro x hx'
    rw [← hletters z₀] at hx'
    exact hlines z₀ x hx'
  have hT := plusWordClassTest_preserved X R ex Cp finite hcoupon U (plusNodeWord Dg letterOf dualAt Y) hl posU hU hUc hW cl
  refine stringSet_preserved hInv hT g hg fun z => ?_
  unfold StringReach.stringSet
  have hst : (plusStringReach X R ex Dg c₀ lv nu letterOf hx slotOf).station ς (ς, cc) :=
    ⟨rfl, ⟨U, posU, hl, hU, hUc⟩⟩
  rw [StringReach.reach_spec (plusStringMatch X R ex Dg c₀ lv nu letterOf hx slotOf) Y a z ς (ς, cc) hst]
  refine ⟨fun ⟨hz, he⟩ => ⟨hz, ?_⟩, fun ⟨hz, ⟨pos, hpos, he⟩⟩ => ⟨hz, ?_⟩⟩ <;>
    obtain ⟨hsel, hgz⟩ := hgdef z (by assumption)
  all_goals
    have hlo := (leftOf_selOf (𝐊) (𝐫𝐝) (𝐡𝐫) (plusML X R ex) (plusDI_hA X R ex) (plusDI_hT X R ex)
      (hL := plusDI_hL X R ex) Dg c₀ lv nu letterOf hx slotOf (plusStr_readerCount_dual X R ex)
      (plusML_dualLines X R ex) (plusML_isLine_dual X R ex) Y a z ς ς cc).2
    have hfst := matchOf_fst (𝐊) (𝐫𝐝) (𝐡𝐫) (plusML X R ex) (plusDI_hA X R ex) (plusDI_hT X R ex)
      (hL := plusDI_hL X R ex) Dg c₀ lv nu letterOf hx slotOf Y a z ς (ς, cc)
    rw [nodePerm_eq_wordPerm Dg letterOf dualAt (plus_sigma_dual X R ex) Y] at hfst
  · obtain ⟨pos₀, hpos₀⟩ := hgdef z hz
    refine ⟨pos₀, hpos₀.2, ?_⟩
    rw [← hpos₀.1, hlo, Option.bind_some]
    rw [← he]
    show (plusVisibleClasses X R ex).classOf (leftLift (𝐓𝐋).σ (plusNodeWord Dg letterOf dualAt Y) ς) _ =
      (plusVisibleClasses X R ex).classOf (matchOf _ _ Y a z ς (ς, cc)).1 (matchOf _ _ Y a z ς (ς, cc)).2
    rw [hfst]
    rfl
  · obtain ⟨pos₀, hpos₀⟩ := hgdef z hz
    have hp : pos = pos₀ := posCode_injective (le_refl _) _ (hpos.symm.trans hpos₀.2)
    subst hp
    rw [← hpos₀.1, hlo, Option.bind_some] at he
    rw [← he]
    show (plusVisibleClasses X R ex).classOf (matchOf _ _ Y a z ς (ς, cc)).1 (matchOf _ _ Y a z ς (ς, cc)).2 =
      (plusVisibleClasses X R ex).classOf (leftLift (𝐓𝐋).σ (plusNodeWord Dg letterOf dualAt Y) ς) _
    rw [hfst]
    rfl

end SymPlGH.Paper.Section14Record
