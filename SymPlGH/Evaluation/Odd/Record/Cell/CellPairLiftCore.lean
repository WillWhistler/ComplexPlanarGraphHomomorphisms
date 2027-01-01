module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTwoPairGrade
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTwoPairRealizedTwo
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotConjTwo
public import SymPlGH.Evaluation.Odd.Detectors.BridgeTwoPairTwo
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The two-pair symmetry of two codes of the cell from the double crossing of their lift words (Lemma 15.17)

Lemma 15.17 (the relative crossing between the transports at two independent slot pairs is an
actual ordinary crossing whose square with the reverse is the identity; the crossings of the codes on their ranges
are the crossings of the lifts), Lemmas 13.27 and 15.16.

A code of the cell has **lift data** (`CellLiftData`) when the anchored range `k` of a projection `e` of the word of two
lifts, carried by the passages of the word, is realized in the word of the realization list of the code through an
actual isometry `K` of the word of the lifts, with `(k K)ᴴ (k K) = Π` and the passages of the code, cut by `Π`, the
passages of the range carried along `k K`. The passages of the lift word read in the word of the code through a word
`T` are `l_T = (Kᴴ ▷ T) P (T ◁ K)`, with the range `Q = Kᴴ K` of the lift word. They bridge the cut crossing of the
code through `T` (`CellLiftData.bridge`), carry `Π` (`CellLiftData.carried`) and are natural for every idempotent map
of `T` supported over the whole bank (`CellLiftData.natural`).

For two codes with lift data, **the double crossing of the lift words** (`PairLiftCore`): the passages of the lift word
of the second code through the word of the first, then the slot conjugate of the passages of the lift word of the first
through the word of the second, on the ranges `Q_t ⊗ Q_g`, give `Q_t ⊗ Q_g`, for every slot permutation `g`. It gives
the two-pair symmetry of the cut crossings of the two codes (`twoPairSymm₂_of_pairLiftCore`). At the grade code with
its lift word (`gradeLiftData`) it is `GradeLiftCore`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.EDagY Notation.EActY Notation.AlphY Notation.RngY Notation.GP_2 Notation.GEY_2
  Notation.CEY_2 Notation.LP Notation.UReal

/-! ### The realizations of the probes and of the total-zero lifts -/


open scoped Notation.LObjY Notation.RY Notation.EWY Notation.FullCY Notation.YB Notation.PcY Notation.passcY
  Notation.BBY Notation.UC Notation.WC

/-- **The cut crossing of a code of the cell through a tree of letters**: the projection of the code at the input,
then the cable of its passages through the letters, each cut by the projection at its output. -/
abbrev sortCut (c : Y.CellSortCode) (x : WireTree) : (WC c) ⊗ (RY).evalTree x ⟶ (RY).evalTree x ⊗ (WC c) :=
  (Y.sortProj c ▷ (RY).evalTree x) ≫ (RY).cab (Y.sortCutPass c) x

/-- The sort cuts are actual. -/
theorem sortCut_act (c : Y.CellSortCode) (x : WireTree) : (RY).act (Y.sortCut c x) :=
  (RY).act_comp ((RY).act_whiskerRight (Y.sortProj_actual c) _)
    ((RY).cab_act (fun b => (RY).act_comp (Y.sortPass_actual c b) ((RY).act_whiskerLeft _ (Y.sortProj_actual c))) _)

set_option maxHeartbeats 1400000 in
set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- **Lift data of a code of the cell** (Lemma 15.17): the anchored range `k` of a projection `e` of the word of the
lifts `a`, `b`, carried by the passages of the word; an actual isometry `K` of the word of the lifts into the word of
the realization list of the code with `(k K)ᴴ (k K) = Π`; and the passage of the code through each letter, cut by `Π`
on both sides, the passage of the range carried along `k K`. -/
structure CellLiftData (c : Y.CellSortCode) where
  /-- The first lift of the word. -/
  a : Bool ⊕ Bool
  /-- The second lift of the word. -/
  b : Bool ⊕ Bool
  /-- The anchored range. -/
  R : EWY
  /-- The inclusion of the range into the word of the lifts. -/
  k : R ⟶ Y.liftPairWord a b
  /-- The projection of the word of the lifts on the range. -/
  e : Y.liftPairWord a b ⟶ Y.liftPairWord a b
  hk : k ≫ (EDagY).adjoint k = 𝟙 R
  hke : (EDagY).adjoint k ≫ k = e
  he : ∀ β, (e ▷ (ExtCY).letter β) ≫ Y.liftPairPass a b β = Y.liftPairPass a b β ≫ ((ExtCY).letter β ◁ e)
  /-- The realization of the word of the lifts in the word of the code. -/
  K : Y.liftPairWord a b ⟶ UC c
  hK : K ≫ (EDagY).adjoint K = 𝟙 _
  hKA : K ∈ (EActY).actual
  hE : (EDagY).adjoint (k ≫ K) ≫ (k ≫ K) = (Y.sortProj c).hom.hom
  hb : ∀ β, ((Y.sortProj c).hom.hom ▷ (ExtCY).letter β) ≫ (Y.sortPass c β).hom.hom ≫
      ((ExtCY).letter β ◁ (Y.sortProj c).hom.hom) =
    ((Y.sortProj c).hom.hom ▷ (ExtCY).letter β) ≫ ((EDagY).adjoint (k ≫ K) ▷ (ExtCY).letter β) ≫
      ((k ▷ (ExtCY).letter β) ≫ Y.liftPairPass a b β ≫ ((ExtCY).letter β ◁ (EDagY).adjoint k)) ≫
        ((ExtCY).letter β ◁ (k ≫ K)) ≫ ((ExtCY).letter β ◁ (Y.sortProj c).hom.hom)

namespace CellLiftData

variable {Y} {c : Y.CellSortCode} (L : Y.CellLiftData c)

/-- The range of the lift word in the word of the code, `Q = Kᴴ K`, as a map of words. -/
def Q : (WC c) ⟶ (WC c) :=
  ObjectProperty.homMk (InducedCategory.homMk ((EDagY).adjoint L.K ≫ L.K))

/-- **The passages of the lift word read in the word of the code through a tree of letters**,
`l_T = (Kᴴ ▷ T) P (T ◁ K)`, as a map of words. -/
def U (x : WireTree) : (WC c) ⊗ (RY).evalTree x ⟶ (RY).evalTree x ⊗ (WC c) :=
  ObjectProperty.homMk (InducedCategory.homMk (((EDagY).adjoint L.K ▷ Y.treeObj x) ≫
    Y.liftCab (Y.liftPairPass L.a L.b) x ≫ (Y.treeObj x ◁ L.K)))

/-- The projection of the lift data is `Kᴴ K`. -/
theorem Q_hom : L.Q.hom.hom = (EDagY).adjoint L.K ≫ L.K := rfl

/-- The lift map of the lift data at a tree is the adjoint inclusion beside the tree, the lift
    cable and the inclusion beside the tree. -/
theorem U_hom (x : WireTree) : (L.U x).hom.hom = ((EDagY).adjoint L.K ▷ Y.treeObj x) ≫
    Y.liftCab (Y.liftPairPass L.a L.b) x ≫ (Y.treeObj x ◁ L.K) := rfl

/-- The adjoint inclusions followed by the inclusions of the lift data give the projection of the
    sort code. -/
theorem hE₂ : ((EDagY).adjoint L.K ≫ (EDagY).adjoint L.k) ≫ (L.k ≫ L.K) = (Y.sortProj c).hom.hom := by
  rw [← (EDagY).adjoint_comp]
  exact L.hE

/-- The composite inclusion of the lift data is an isometry. -/
theorem ι_iso : (L.k ≫ L.K) ≫ (EDagY).adjoint (L.k ≫ L.K) = 𝟙 _ :=
  iso_comp_iso (EDagY) L.hk L.hK

/-- The lift maps of the lift data are actual. -/
theorem U_act (x : WireTree) : (RY).act (L.U x) :=
  (EActY).comp_mem ((EActY).whiskerRight_mem _ ((EActY).adjoint_mem L.hKA))
    ((EActY).comp_mem (Y.liftCab_actual _ (fun b => (ChainData.tensorLeft_actual
      ((Y.cellCodeFamily).letters_actual L.a (.inl b)) ((Y.cellCodeFamily).letters_actual L.b (.inl b)) :
        Y.liftPairPass L.a L.b b ∈ (EActY).actual)) _)
      ((EActY).whiskerLeft_mem _ L.hKA))

/-- The projection of the lift data is actual. -/
theorem Q_act : (RY).act L.Q :=
  (EActY).comp_mem ((EActY).adjoint_mem L.hKA) L.hKA

include L in
/-- The sort projection is idempotent. -/
theorem proj_idem : Y.sortProj c ≫ Y.sortProj c = Y.sortProj c :=
  Y.homW_ext (realize_E_idem L.hK L.hk L.hke L.hE₂)

/-- The projection of the lift data is idempotent. -/
theorem Q_idem : L.Q ≫ L.Q = L.Q :=
  Y.homW_ext (realize_Q_idem L.hK)

/-- The projection of the lift data fixes the sort projection on the right. -/
theorem proj_Q : Y.sortProj c ≫ L.Q = Y.sortProj c :=
  Y.homW_ext (realize_E_Q L.hK L.hke L.hE₂)

/-- The projection of the lift data fixes the sort projection on the left. -/
theorem Q_proj : L.Q ≫ Y.sortProj c = Y.sortProj c :=
  Y.homW_ext (realize_Q_E L.hK L.hke L.hE₂)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6400000 in
/-- **The cut crossing of the code through a tree of letters is bridged to the passages of the lift word read in the
word of the code** (Lemma 15.17), as maps of words. -/
theorem bridge (x : WireTree) :
    (Y.sortProj c ▷ (RY).evalTree x) ≫ Y.sortCut c x =
      (Y.sortProj c ▷ (RY).evalTree x) ≫ (Y.sortProj c ▷ (RY).evalTree x) ≫ L.U x ≫
        ((RY).evalTree x ◁ Y.sortProj c) ≫ ((RY).evalTree x ◁ Y.sortProj c) := by
  have hb' : ∀ β, ((Y.sortProj c).hom.hom ▷ (ExtCY).letter β) ≫ (Y.sortCutPass c β).hom.hom =
      ((Y.sortProj c).hom.hom ▷ (ExtCY).letter β) ≫ ((EDagY).adjoint (L.k ≫ L.K) ▷ (ExtCY).letter β) ≫
        ((L.k ▷ (ExtCY).letter β) ≫ Y.liftPairPass L.a L.b β ≫ ((ExtCY).letter β ◁ (EDagY).adjoint L.k)) ≫
          ((ExtCY).letter β ◁ (L.k ≫ L.K)) ≫ ((ExtCY).letter β ◁ (Y.sortProj c).hom.hom) := fun β => by
    rw [Y.sortCutPass_hom]
    exact L.hb β
  have bx := Y.sortCutCab_bridge c L.hE L.ι_iso _ hb' x
  have hcomp := Y.liftCab_compress (Y.liftPairPass L.a L.b) L.hk L.hke L.he x
  rw [(EDagY).adjoint_comp, hcomp] at bx
  have hb := cutBridge_realize L.hK L.hk L.hke L.hE₂ bx
  have hEE := realize_E_idem L.hK L.hk L.hke L.hE₂
  have e1 : ((Y.sortProj c).hom.hom ▷ Y.treeObj x) ≫ ((Y.sortProj c).hom.hom ▷ Y.treeObj x) =
      (Y.sortProj c).hom.hom ▷ Y.treeObj x := by rw [← comp_whiskerRight, hEE]
  have h2 := (Category.assoc ((Y.sortProj c).hom.hom ▷ Y.treeObj x) ((Y.sortProj c).hom.hom ▷ Y.treeObj x)
      ((RY).cab (Y.sortCutPass c) x).hom.hom).symm.trans
    ((congrArg (fun t => t ≫ ((RY).cab (Y.sortCutPass c) x).hom.hom) e1).trans hb)
  apply Y.homW_ext
  simp only [sortCut, rcomp_hom, rwhiskerLeft_hom, rwhiskerRight_hom, U_hom]
  exact h2

set_option maxRecDepth 8000 in
/-- **The passages of the lift word read in the word of the code carry the projection of the code.** -/
theorem carried (x : WireTree) :
    (Y.sortProj c ▷ (RY).evalTree x) ≫ L.U x = L.U x ≫ ((RY).evalTree x ◁ Y.sortProj c) := by
  apply Y.homW_ext
  simp only [rcomp_hom, rwhiskerLeft_hom, rwhiskerRight_hom, U_hom]
  exact realize_carried L.hK L.hke L.hE₂ (Y.liftCab_carried (Y.liftPairPass L.a L.b) L.he x)

set_option maxRecDepth 8000 in
/-- **The passages of the lift word read in the word of the code are natural for every idempotent map of the tree
supported over the whole bank** (the projection rule, Lemma 15.16). -/
theorem natural (x : WireTree) (ψ : (RY).evalTree x ⟶ (RY).evalTree x)
    (hA : (AlphY).realize ψ.hom.hom ∈ (FullCY).actual)
    (hI : (AlphY).realize ψ.hom.hom ≫ (AlphY).realize ψ.hom.hom = (AlphY).realize ψ.hom.hom) :
    ((WC c) ◁ ψ) ≫ L.U x = L.U x ≫ (ψ ▷ (WC c)) := by
  apply Y.homW_ext
  simp only [rcomp_hom, rwhiskerLeft_hom, rwhiskerRight_hom, U_hom]
  exact realize_natural (Y.liftPairCab_natural L.a L.b x x ψ (fun y _ => Y.codeLifts_projRule_full y _ _ hA hI))

end CellLiftData

/-- **The double crossing of the lift words of two codes with their slot conjugates on the ranges of the lift words**
(Lemma 15.16 for the lifts at the slots of the cell and at their images, Lemma 15.17): for every slot permutation `g`
and maps `Q_g`, `l_g` whose opened transports are the conjugates by `α_g` of those of the range of the lift word of the
second code and of its passages through the word of the first, the passages of the lift word of the first code through
the word of the second, then `l_g`, on `Q ⊗ Q_g`, give `Q ⊗ Q_g`. -/
def PairLiftCore {ct cs : Y.CellSortCode} (Lt : Y.CellLiftData ct) (Ls : Y.CellLiftData cs) : Prop :=
  ∀ (g : SlotPerm (S.outer.slotCount Y.O.sort)) (Qg : (WC cs) ⟶ (WC cs)) (lg : (WC cs) ⊗ (WC ct) ⟶ (WC ct) ⊗ (WC cs)),
    OpenedTr Y Qg.hom (kronConj (Y.O.res.α g) (cmpFM Y Ls.Q)) →
    OpenedTr Y lg.hom (kronConj (Y.O.res.α g) (cmpFM Y (Ls.U (WireTree.ofList (Y.sortList ct))))) →
    (Lt.Q ⊗ₘ Qg) ≫ Lt.U (WireTree.ofList (Y.sortList cs)) ≫ (Qg ⊗ₘ Lt.Q) ≫ lg ≫ (Lt.Q ⊗ₘ Qg) = Lt.Q ⊗ₘ Qg

set_option maxHeartbeats 1600000 in
/-- **The two-pair symmetry of the cut crossings of two codes from the double crossing of their lift words**
(Lemma 15.17). -/
theorem twoPairSymm₂_of_pairLiftCore {cs ct : Y.CellSortCode} (Ls : Y.CellLiftData cs) (Lt : Y.CellLiftData ct)
    (hcore : Y.PairLiftCore Lt Ls) :
    Y.TwoPairSymm₂ (Y.sortProj cs) (Y.sortProj ct) (Y.sortCut cs (WireTree.ofList (Y.sortList ct)))
      (Y.sortCut ct (WireTree.ofList (Y.sortList cs))) := by
  have he : (RY).act (Y.sortProj cs) := Y.sortProj_actual cs
  have hf : (RY).act (Y.sortProj ct) := Y.sortProj_actual ct
  have hx := Y.sortCut_act cs (WireTree.ofList (Y.sortList ct))
  have hy := Y.sortCut_act ct (WireTree.ofList (Y.sortList cs))
  have hls := Ls.U_act (WireTree.ofList (Y.sortList ct))
  have tE := (openedTr_of_act Y he).1
  have tF := (openedTr_of_act Y hf).1
  have tLs := (openedTr_of_act Y hls).1
  have tQ := (openedTr_of_act Y Ls.Q_act).1
  refine Y.twoPairSymm₂_of_realized he hf hy (fun g => ?_)
  have hu := Fine.slotAct_adj_mul Y.O.res g
  obtain ⟨eg, teg, feg, ieg⟩ := Y.exists_slotConj₁ he Ls.proj_idem g
  obtain ⟨f', tf', ff', if'⟩ := Y.exists_slotConj₁ hf Lt.proj_idem g⁻¹
  obtain ⟨Qg, tQg, -, -⟩ := Y.exists_slotConj₁ Ls.Q_act Ls.Q_idem g
  obtain ⟨xg, txg⟩ := Y.exists_slotConj_act hx g
  obtain ⟨lg, tlg⟩ := Y.exists_slotConj_act hls g
  have egi : eg ≫ eg = eg := ObjectProperty.hom_ext _
    (idem_of_openedTr_conj Y (cmpFM_idem Y he Ls.proj_idem) hu teg)
  -- the bridges of the crossing and of the slot conjugate of the reverse
  have hyb := Lt.bridge (WireTree.ofList (Y.sortList cs))
  have hx' : (eg ▷ (WC ct)) ≫ xg = (eg ▷ (WC ct)) ≫ (eg ▷ (WC ct)) ≫ lg ≫ ((WC ct) ◁ eg) ≫ ((WC ct) ◁ eg) :=
    ObjectProperty.hom_ext _ (Y.bridge_slotConj₂ g (WC ct).property tE tE tE (openedTr_of_act Y hx).1 tLs teg teg teg
      txg tlg (congrArg (fun φ => φ.hom) (Ls.bridge (WireTree.ofList (Y.sortList ct)))))
  -- naturality of the passages for the conjugate projections
  have hlE := Lt.natural (WireTree.ofList (Y.sortList cs)) eg feg ieg
  have hlE'' := Ls.natural (WireTree.ofList (Y.sortList ct)) f' ff' if'
  have hlE' : ((WC cs) ◁ Y.sortProj ct) ≫ lg = lg ≫ (Y.sortProj ct ▷ (WC cs)) :=
    ObjectProperty.hom_ext _ (Y.square_slotConj₂ g (WC cs).property tf' tLs tF tlg (Y.kronConj_slot_inv g _).symm rfl
      (congrArg (fun φ => φ.hom) hlE''))
  -- the passages carry the projections
  have hc := Lt.carried (WireTree.ofList (Y.sortList cs))
  have hc' : (eg ▷ (WC ct)) ≫ lg = lg ≫ ((WC ct) ◁ eg) :=
    ObjectProperty.hom_ext _ (Y.carried_slotConj₂ g (WC ct).property tE tLs teg tlg rfl rfl
      (congrArg (fun φ => φ.hom) (Ls.carried (WireTree.ofList (Y.sortList ct)))))
  -- the projections lie under the ranges of the lift words
  have hEQ' : eg ≫ Qg = eg := ObjectProperty.hom_ext _
    (Y.comp_slotConj g tE tQ tE teg tQg teg rfl rfl rfl (congrArg (fun φ => φ.hom) Ls.proj_Q))
  have hQE' : Qg ≫ eg = eg := ObjectProperty.hom_ext _
    (Y.comp_slotConj g tQ tE tE tQg teg teg rfl rfl rfl (congrArg (fun φ => φ.hom) Ls.Q_proj))
  have hdbl := projDouble_of_core₂ Lt.proj_idem egi Lt.proj_Q Lt.Q_proj hEQ' hQE' hc hlE hc' hlE'
    (hcore g Qg lg tQg tlg)
  exact ⟨eg, xg, teg, txg, twoPair_of_bridges₂ Lt.proj_idem Lt.proj_idem Lt.proj_idem egi egi egi hyb hx' hlE hlE'
    hdbl⟩


namespace CellLiftData

set_option maxHeartbeats 1200000 in
/-- **The projection `j e jᴴ` of the word of two lifts is natural for its passages** when `j` intertwines the passages
of the lifts with the passages of the code. -/
theorem ofIncl_he (c : Y.CellSortCode) (a b : Bool ⊕ Bool)
    (j : Y.liftPairWord a b ⟶ Detectors.Alpha.aread (AlphY).obj c.U)
    (hn : ∀ β, ObjNatural (((Y.cellCodeFamily).pairLetters a b) (.inl β)) (c.Pw.pass β) j) (β : Bool) :
    ((j ≫ c.e.hom ≫ (EDagY).adjoint j) ▷ (ExtCY).letter β) ≫ Y.liftPairPass a b β =
      Y.liftPairPass a b β ≫ ((ExtCY).letter β ◁ (j ≫ c.e.hom ≫ (EDagY).adjoint j)) := by
  have h₁ : ObjNatural (((Y.cellCodeFamily).pairLetters a b) (.inl β)) (c.Pw.pass β) (j ≫ c.e.hom) :=
    (hn β).comp (show ObjNatural (c.Pw.pass β) (c.Pw.pass β) c.e.hom from c.Pw.natE β)
  have h₂ : ObjNatural (((Y.cellCodeFamily).pairLetters a b) (.inl β))
      (((Y.cellCodeFamily).pairLetters a b) (.inl β)) ((j ≫ c.e.hom) ≫ (EDagY).adjoint j) :=
    ObjNatural.comp h₁ (hn β).adjoint
  rw [Category.assoc] at h₂
  exact h₂

/-- **Lift data of a code through an isometry of the word of two lifts into its word** (Lemma 15.17): for an actual
isometry `j` of the word of the lifts into the word of the code with `e jᴴ j = e = jᴴ j e`, intertwining the passages of
the word of the lifts with the passages of the code, the range `k` of `j e jᴴ`, carried by the passages of the lifts,
and the realization `j ι` of the word of the lifts. -/
def ofIncl (c : Y.CellSortCode) (a b : Bool ⊕ Bool)
    (j : Y.liftPairWord a b ⟶ Detectors.Alpha.aread (AlphY).obj c.U) (hj : j ≫ (EDagY).adjoint j = 𝟙 _)
    (hjA : j ∈ (EActY).actual) (h1 : c.e.hom ≫ (EDagY).adjoint j ≫ j = c.e.hom)
    (h2 : (EDagY).adjoint j ≫ j ≫ c.e.hom = c.e.hom)
    (hn : ∀ β, ObjNatural (((Y.cellCodeFamily).pairLetters a b) (.inl β)) (c.Pw.pass β) j) :
    Y.CellLiftData c :=
  have hE : c.e.hom ≫ c.e.hom = c.e.hom := congrArg InducedCategory.Hom.hom (CellWordCode.e_idem c.K)
  have heA : c.e.hom ∈ (EActY).actual := CellWordCode.he c.K
  have hea : (EDagY).adjoint c.e.hom = c.e.hom := congrArg InducedCategory.Hom.hom (CellWordCode.e_adj c.K)
  have hA : j ≫ c.e.hom ≫ (EDagY).adjoint j ∈ (EActY).actual :=
    (EActY).comp_mem hjA ((EActY).comp_mem heA ((EActY).adjoint_mem hjA))
  let Sp := ReadWords.extSplit (fun a => ((RngY) a).iso) (fun a => ((RngY) a).proj) (j ≫ c.e.hom ≫ (EDagY).adjoint j)
    hA (compressProj_idem _ _ hE h2) (compressProj_adjoint _ _ hea)
  { a := a
    b := b
    R := _
    k := Sp.incl
    e := j ≫ c.e.hom ≫ (EDagY).adjoint j
    hk := Sp.incl_iso
    hke := Sp.incl_proj
    he := ofIncl_he Y c a b j hn
    K := j ≫ (Y.sortIota c).hom
    hK := iso_comp_iso (EDagY) hj (Y.sortIota_iso c)
    hKA := (EActY).comp_mem hjA (Y.sortIota_actual c)
    hE := anchor_range' _ _ _ h1 h2 _ Sp.incl_proj _ (Y.sortProj_hom_hom c)
    hb := fun β => Y.sortPass_range_bridge c β j h1 h2 Sp.incl Sp.incl_proj _ (hn β) }

end CellLiftData

variable (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)

/-- **The lift data of the grade code**: the anchored range of the word of the two total-zero lifts, realized in the
word of the grade code through the realization of the lift word. -/
def gradeLiftData : Y.CellLiftData (Y.gradeSortCode Hd) where
  a := .inr true
  b := .inr false
  R := _
  k := Y.gradeRange.incl
  e := Y.gradeLiftProj
  hk := Y.gradeRange.incl_iso
  hke := Y.gradeRange.incl_proj
  he := fun b => Y.gradeLiftProj_natural b
  K := Y.gradeLiftInclW Hd ≫ (Y.sortIota (Y.gradeSortCode Hd)).hom
  hK := Y.gradeLiftReal_iso Hd
  hKA := Y.gradeLiftReal_actual Hd
  hE := Y.gradeAnchor_range Hd
  hb := fun b => Y.sortPass_proj_bridge Hd b

end RNatCell

end SymPlGH.Evaluation.Odd.Record
