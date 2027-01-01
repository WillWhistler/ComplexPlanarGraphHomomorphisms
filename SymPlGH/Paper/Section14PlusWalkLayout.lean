module

public import SymPlGH.Paper.Section14MovingNamesExpansion
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkInst
public import SymPlGH.Util.KernelRefl

/-!
# The layout, the domain and the codes of a closed text of the expansion `D⁺` (Lemma 14.36)

The walk of the supports at a closed text of the expansion `D⁺` (Lemma 14.36, at the typed datum `plusTD` with the
untyped datum `plusCore`, the twists `plusTwist`, the Morita lines `plusML` and the copy permutations `plusTau` of the
global slots) is read on the layout of the text (`plusLayout`) and its domain, the set `Inv` (`plusInv`) of
Section 14.10. This file gives the objects of the layout and the domain of the walk, with their facts:

* `plusWalkPi`, `plusWalkPi_spec`: the sort maps of the twists of the occurrences of the text;
* `plusWalkG`: the permitted lists of the occurrences of the text;
* `plusWalkDflt`: a default slot of every reader variable (the first slot of its letter);
* `plusWalkD`: **the domain of the text**, the set `Inv`;
* `plusWalk_closed`: the layout of the text is closed under every slot operation of the frame of all sorts, at a
  Mal'tsev operation preserving the supports of the family of the labelled frame;
* `plusWalk_hD`: the domain is preserved by such an operation (`plusInv_preserved`);
* `plusWalkCz`, `plusWalkCz_decodes`: the codes of a point of the text, read block by block with the kind of its
  variable; at a point of the domain they decode the point (`textDomain_decodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
open scoped BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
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

attribute [local instance] Classical.propDecidable

section Layout

variable {q' : ℕ} (hq : (plusTDatum X R ex).slotWidth ≤ q') (ws : WordProgram)
  {c : CExpr (plusRD X R ex).signature} {e₀ : OExpr (plusRD X R ex).signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], e₀⟩, ps))

/-- **The sort maps of the twists of the occurrences of a closed text of the expansion.** -/
abbrev plusWalkPi (g : Fin (Fintype.card ((𝐓𝐋𝐔).OccVar e₀ (CExpr.selectOf (plusX X R ex) ws hE)))) :
    Equiv.Perm (plusTDatum X R ex).sorts :=
  plusPi X R ex (plusOccTwist (plusX X R ex) ws hE g)

/-- The first component of the copy permutation of the twist of an occurrence, applied to a slot, is the sort map of
the occurrence at the sort of the slot. -/
theorem plusWalkPi_spec (g : Fin (Fintype.card ((𝐓𝐋𝐔).OccVar e₀ (CExpr.selectOf (plusX X R ex) ws hE))))
    (x : Σ t, Fin ((plusTDatum X R ex).slots t)) :
    (plusTau X R ex (plusOccTwist (plusX X R ex) ws hE g) x).1 = plusWalkPi ws hE g x.1 :=
  plusPi_spec X R ex _ x

/-- **The permitted lists of the occurrences of a closed text of the expansion**: at an occurrence, the permitted
lists of its coupon at the class of its node, moved by the twist of the occurrence. -/
abbrev plusWalkG :
    Fin (Fintype.card ((𝐓𝐋𝐔).OccVar e₀ (CExpr.selectOf (plusX X R ex) ws hE))) → Set (plusTDatum X R ex).Perms :=
  occPermitted (𝐓𝐋𝐔) (plusX X R ex) ws (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws) hE (plusML X R ex)
    (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)

/-- **A default slot of every reader variable of a closed text of the expansion**: the first slot of its letter. -/
def plusWalkDflt (hpos : ∀ a, 0 < (plusTDatum X R ex).readerCount a)
    (r : Fin (Fintype.card ((𝐓𝐋𝐔).RdVar e₀ (CExpr.selectOf (plusX X R ex) ws hE)))) :
    Fin ((plusTDatum X R ex).slots ((plusTDatum X R ex).sortFrameSort Finset.univ
      ((plusTDatum X R ex).sortFrameCode Finset.univ ((plusTDatum X R ex).letterSort
        ((𝐓𝐋𝐔).rdLetter e₀ (CExpr.selectOf (plusX X R ex) ws hE) r)) (Finset.mem_univ _)))) :=
  ⟨0, by
    rw [RecordDatum.sortFrameSort_code]
    kernel_exact hpos ((𝐓𝐋𝐔).rdLetter e₀ (CExpr.selectOf (plusX X R ex) ws hE) r)⟩

/-- **The domain of a closed text of the expansion** (Lemma 14.36; Section 14.10, 'Permitted lists'): the set `Inv`,
the tuples whose block at every occurrence is the slot block of a permitted list of its coupon at the class of its
node, moved by the twist of the occurrence, and whose leg at every reader is a slot of the sort of its letter. -/
abbrev plusWalkD (words : List GroupWordNode) :
    (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) hq e₀ (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin q') →
      Prop :=
  plusInv hq (plusX X R ex) ws hE words

variable {op : Fin q' → Fin q' → Fin q' → Fin q'}

/-- **The layout of a closed text of the expansion is closed under the slot operation** (Lemmas 13.27 and 14.36): at
a Mal'tsev operation preserving the supports of the family of the labelled frame, for every slot operation `hop` of
the frame of all sorts. -/
theorem plusWalk_closed (hop : TwistOperation ((plusTDatum X R ex).sortFrame hq Finset.univ) op)
    (hmal : IsMalTsev op) (hF : PlusFamilyOp X R ex hq op) (words : List GroupWordNode) :
    hop.Closed ((𝐓𝐋𝐔).textLayout (plusTD_laws X R ex) hq e₀ (CExpr.selectOf (plusX X R ex) ws hE) Finset.univ
      (plusTau X R ex) (plusOccTwist (plusX X R ex) ws hE) (plusWalkPi ws hE) (plusWalkPi_spec ws hE)
      (fun _ _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) (plusWalkG ws hE)
      (fun _ => Finset.mem_univ _) words) :=
  plusLayout_closed hq (plusX X R ex) ws hE hmal hF words

/-- **The domain of a closed text of the expansion is preserved by the operation** (Lemmas 13.27 and 14.36;
`plusInv_preserved`). -/
theorem plusWalk_hD (hmal : IsMalTsev op) (hF : PlusFamilyOp X R ex hq op) (words : List GroupWordNode) :
    PreservesRelation op (plusWalkD hq ws hE words) :=
  plusInv_preserved hq (plusX X R ex) ws hE hmal hF words

/-- **The domain of a closed text of the expansion is the domain of its layout.** -/
theorem plusWalk_hDt (words : List GroupWordNode)
    (z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) hq e₀ (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin q')
    (hz : plusWalkD hq ws hE words z) :
    (𝐓𝐋𝐔).TextDomain (plusTD_laws X R ex) hq e₀ (CExpr.selectOf (plusX X R ex) ws hE) Finset.univ
      (plusTau X R ex) (plusOccTwist (plusX X R ex) ws hE) (plusWalkPi ws hE) (plusWalkPi_spec ws hE)
      (fun _ _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) (plusWalkG ws hE)
      (fun _ => Finset.mem_univ _) words z :=
  hz

variable {d : ℕ} (code : (plusTDatum X R ex).Perms ↪ Fin d)

/-- **The codes of a point of a closed text of the expansion**: every block of the point decoded with the kind of its
variable (`blockDecodeProgram`, as the program of the codes of a tuple reads it), the code of `1` at a block of no
code. -/
def plusWalkCz
    (z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) hq e₀ (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin q') :
    Fin ps.length → Fin d := fun j =>
  (blockDecodeProgram (kindBlockList (RecordCodeLegs.ofSlots (plusTDatum X R ex) hq (plusTD_laws X R ex)) code)
    (kindWidthMax (RecordCodeLegs.ofSlots (plusTDatum X R ex) hq (plusTD_laws X R ex)))
    (kindBits (plusTDatum X R ex).letters) (code 1)).run
    (((𝐓𝐋𝐔).liftKindAt 1 e₀ (CExpr.selectOf (plusX X R ex) ws hE j)).kindIndex,
      List.ofFn (blocksOf ((𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) hq e₀ (CExpr.selectOf (plusX X R ex) ws hE)) z j))

/-- **The codes of a point of the domain decode the point** (Lemma 14.36): its blocks are the blocks of codes of the
kinds of its variables (`textDomain_decodes`), and a block of a code of a kind is the block of no other code of the
kind. -/
theorem plusWalkCz_decodes (hrd : ∀ a, (plusTDatum X R ex).readerCount a ≤ d) (words : List GroupWordNode)
    (z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) hq e₀ (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin q')
    (hz : plusWalkD hq ws hE words z) :
    Decodes ((𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) hq e₀ (CExpr.selectOf (plusX X R ex) ws hE))
      (fun j => (RecordCodeLegs.ofSlots (plusTDatum X R ex) hq (plusTD_laws X R ex)).kindBlocks code
        ((𝐓𝐋𝐔).liftKindAt 1 e₀ (CExpr.selectOf (plusX X R ex) ws hE j)).kindIndex)
      (plusWalkCz hq ws hE code z) z := by
  obtain ⟨cz, hcz, -⟩ := (𝐓𝐋𝐔).textDomain_decodes (plusTD_laws X R ex) hq e₀
    (CExpr.selectOf (plusX X R ex) ws hE) Finset.univ (plusTau X R ex) _ _ _ _ _ _ words code hrd z hz
  have e : plusWalkCz hq ws hE code z = cz := funext fun j => by
    have hc : kindBlockList (RecordCodeLegs.ofSlots (plusTDatum X R ex) hq (plusTD_laws X R ex)) code
        ((𝐓𝐋𝐔).liftKindAt 1 e₀ (CExpr.selectOf (plusX X R ex) ws hE j)).kindIndex (cz j) =
        some (List.ofFn (blocksOf ((𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) hq e₀
          (CExpr.selectOf (plusX X R ex) ws hE)) z j)) := by
      have h := hcz j
      dsimp only at h
      unfold kindBlockList
      rw [h]
      rfl
    exact blockDecodeProgram_run (kindBlockList (RecordCodeLegs.ofSlots (plusTDatum X R ex) hq (plusTD_laws X R ex))
      code) (kindWidthMax (RecordCodeLegs.ofSlots (plusTDatum X R ex) hq (plusTD_laws X R ex)))
      (kindBits (plusTDatum X R ex).letters) (code 1)
      hc (fun c' hc' => kindBlockList_inj (RecordCodeLegs.ofSlots (plusTDatum X R ex) hq (plusTD_laws X R ex)) code
        hc hc')
      (by
        rw [List.length_ofFn]
        exact Nat.le_succ_of_le
          (kindWidth_le_max (RecordCodeLegs.ofSlots (plusTDatum X R ex) hq (plusTD_laws X R ex)) _))
  rw [e]
  exact hcz

end Layout

end SymPlGH.Paper.Section14Record
