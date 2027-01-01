module

public import SymPlGH.Paper.Section14PlusDatumInputs
public import SymPlGH.Even.Direct.Route.RouteVisibleClasses

/-!
# The class that a string of `D⁺` reaches is a preserved set (proof of Lemma 14.36)

The visible classes of `D⁺` are those of the kit of the loop transport of the expansion (`plusVisibleClasses`, the
visible classes of the route machinery at the typed datum `plusTD` over the datum `plusCore`, for the Morita lines
`plusML`, whose line letters are total lines closed under the dual, `plusDI_hL`). For a word `W` of line letters
read from a block `c`, `c` reached from the reading block by a station string `U` of line letters, the set of the codes
of the reader slots of `W` at which `W` carries `c` into a given visible class is preserved by the slot operation `φ`
of the fold (`plusWordClassTest_preserved`): this is the set `S_{Y,a,ς,ω,H}` of the proof of Lemma 14.36. The
separating tests of the class enclosed in the loops of `U` and `W` are records of the expansion, zero or scaled
members of the family of the labelled frame (Lemma 14.35), and `φ` is Mal'tsev (so idempotent) and preserves the
supports of the members (`plusDI_hmal`, `plusDI_hfam`).

* `plusVisibleClasses`: **the visible classes of `D⁺`**;
* `plusClassRep`, `plusClassOf_rep`: a representative pair of a lift and a block of every visible class;
* `plusClassOf_eq_iff`: two pairs lie in one visible class exactly when they are line-connected, at one lift, with
  the same test supports;
* `plusTest_ne_zero_congr`: **every test is nonzero on all of a visible class or on none of it**;
* `plusOp_idem`: the slot operation `φ` is idempotent;
* `plusWordClassTest_preserved`: **the set of the codes at which a string carries a station into a visible class is
  preserved by `φ`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen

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

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the typed datum of the expansion. -/
local notation "𝐓𝐋" => routeLifted (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a

/-- **The visible classes of `D⁺`** (Section 14.10, 'Visible classes'; the proof of Lemma 14.36): the visible classes of
the kit of the loop transport of the expansion, at its Morita lines, whose line letters are total lines closed under the
dual. -/
abbrev plusVisibleClasses : WordClasses (𝐓𝐋) (plusML X R ex) :=
  routeVisibleClasses (plusTD X R ex) (plusCore X R ex) 𝐟 𝐜 (routePerm X) (plusTD_laws X R ex) (plusTwist X R ex)
    (𝐫𝐝) (𝐡𝐫) (plusML X R ex) (plusDI_mate X) (plusDI_hA1 X R ex) (plusDI_hf₀ X R ex) (plusDI_hf X R ex)
    (plusDI_hA X R ex) (plusDI_hT X R ex) (plusDI_hL X R ex)

/-- **A representative of a visible class of `D⁺`**: a pair of a lift and a block in the class. -/
abbrev plusClassRep (K : Fin (plusVisibleClasses X R ex).classes) : Equiv.Perm (ClassVariant D DL DR C) ×
    Fin (plusML X R ex).blocks :=
  (plusVisibleClasses X R ex).rep K

theorem plusClassOf_rep (K : Fin (plusVisibleClasses X R ex).classes) :
    (plusVisibleClasses X R ex).classOf (plusClassRep X R ex K).1 (plusClassRep X R ex K).2 = some K :=
  (plusVisibleClasses X R ex).classOf_rep K

/-- **Two pairs lie in one visible class of `D⁺` exactly when they are line-connected, at one lift, with the same test
supports.** -/
theorem plusClassOf_eq_iff (ρ ρ' : Equiv.Perm (ClassVariant D DL DR C)) (c c' : Fin (plusML X R ex).blocks) :
    (plusVisibleClasses X R ex).classOf ρ c = (plusVisibleClasses X R ex).classOf ρ' c' ↔
      LiftedLetters.visRel (plusTD_laws X R ex) (𝐓𝐋) (routeMatM (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
        (plusML X R ex) (ρ, c) (ρ', c') :=
  (routeLoopCaps (plusTD X R ex) (plusCore X R ex) 𝐟 𝐜 (routePerm X) (plusTD_laws X R ex) (plusTwist X R ex)
    (plusDI_mate X) (plusDI_hA1 X R ex) (plusDI_hf₀ X R ex) (plusDI_hf X R ex)).visibleClasses_classOf_eq_iff
    (plusML X R ex) (plusDI_hA X R ex) (plusDI_hT X R ex) (plusDI_hL X R ex) ρ ρ' c c'

/-- **Every test of `D⁺` is nonzero on all of a visible class or on none of it** (the definition of the visible
classes; the class-invariance of the values of the discs at their stations, whose nonvanishing is that of a test): at
two pairs of one visible class a closed expression with the list `1` at its root has nonzero readings at both or at
neither. -/
theorem plusTest_ne_zero_congr {ρ ρ' : Equiv.Perm (ClassVariant D DL DR C)} {c c' : Fin (plusML X R ex).blocks}
    (h : (plusVisibleClasses X R ex).classOf ρ c = (plusVisibleClasses X R ex).classOf ρ' c')
    (Dg : Expr (routeSignatureM (plusCore X R ex) 𝐟 𝐜) [] [])
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) Dg) (htop : Expr.top Dg ℓ = 1) :
    twReadAt (plusTDatum X R ex) (plusTD_laws X R ex) (𝐓𝐋) (routeMatM (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (𝐫𝐝)
        ((𝐓𝐋).liftedReader (𝐫𝐝) (𝐡𝐫)) (plusML X R ex) c ρ Dg ℓ ≠ 0 ↔
      twReadAt (plusTDatum X R ex) (plusTD_laws X R ex) (𝐓𝐋) (routeMatM (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (𝐫𝐝)
        ((𝐓𝐋).liftedReader (𝐫𝐝) (𝐡𝐫)) (plusML X R ex) c' ρ' Dg ℓ ≠ 0 :=
  ((plusClassOf_eq_iff X R ex ρ ρ' c c').mp h).2.2 Dg ℓ htop

variable (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
  (hcoupon : PlusTDCouponsMemT X R ex)

/-- **The slot operation of the fold is idempotent**, being Mal'tsev. -/
theorem plusOp_idem (v : Fin (plusTDatum X R ex).slotWidth) : plusDI_op X R ex Cp finite hcoupon v v v = v :=
  (plusDI_hmal X R ex Cp finite hcoupon).1 v v

/-- **The set of the codes at which a string of `D⁺` carries a station into a visible class is preserved**
(the proof of Lemma 14.36, 'the sets are preserved'): for a station string `U` of line letters carrying the reading
block to the block `c`, and a word `W` of line letters read from `c` at the lift `l` of the station, the codes of the
reader slots of `W` at which `W` carries `c` into the visible class `cl` form a relation preserved by `φ`. The
separating tests of `cl` enclosed in the loops of `W` and `U` are records of the expansion, zero or scaled members of
the family of the labelled frame (Lemma 14.35). -/
theorem plusWordClassTest_preserved (U W : List (Fin (2 * (routeKeyData X R).names.length)))
    {l : Equiv.Perm (ClassVariant D DL DR C)} (hl : leftLift (𝐓𝐋).σ U 1 = l)
    (posU : (i : Fin ((𝐓𝐋).word U (leftLift (𝐓𝐋).σ U 1)).length) →
      Fin ((plusTDatum X R ex).readerCount (((𝐓𝐋).word U (leftLift (𝐓𝐋).σ U 1)).get i)))
    (hU : ∀ x ∈ (𝐓𝐋).word U (leftLift (𝐓𝐋).σ U 1), (plusML X R ex).isLine x) {c : Fin (plusML X R ex).blocks}
    (hUc : (plusML X R ex).leftOf (selectedAt ((𝐓𝐋).word U (leftLift (𝐓𝐋).σ U 1)) posU)
      (plusML X R ex).readingBlock = some c)
    (hW : ∀ x ∈ (𝐓𝐋).word W (leftLift (𝐓𝐋).σ W l), (plusML X R ex).isLine x)
    (cl : Fin (plusVisibleClasses X R ex).classes) :
    PreservesRelation (plusDI_op X R ex Cp finite hcoupon) (fun t => ∃ pos,
      t = posCode (le_refl _) ((𝐓𝐋).word W (leftLift (𝐓𝐋).σ W l)) pos ∧
      ((plusML X R ex).leftOf (selectedAt ((𝐓𝐋).word W (leftLift (𝐓𝐋).σ W l)) pos) c).bind
        ((plusVisibleClasses X R ex).classOf (leftLift (𝐓𝐋).σ W l)) = some cl) :=
  routeWordClassTest_preserved (plusTD X R ex) (plusCore X R ex) 𝐟 𝐜 (routePerm X) (plusTD_laws X R ex)
    (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusML X R ex) (le_refl _) (plusDI_hA X R ex) (plusDI_hT X R ex)
    (plusDI_mate X) (plusDI_hA1 X R ex) (plusDI_hf₀ X R ex) (plusDI_hf X R ex) (RingHom.id _)
    (plusDI_hφ X) (plusDI_Hc X R ex) (textLabelCode (plusTDatum X R ex))
    (readerCount_le_textLabelCount (plusTDatum X R ex)) (plusDI_hL X R ex) (plusDI_hmal X R ex Cp finite hcoupon)
    (plusDI_hfam X R ex Cp finite hcoupon) U W hl posU hU hUc hW cl

end SymPlGH.Paper.Section14Record
