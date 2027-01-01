module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyPassage
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentCarry
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The copy at a point in list form

The new codes `ts` at the position pairs `cs` as a list (`codesAtPairs`), the identification of the coordinates of the
copy word of the list with those of the cell words of the codes side by side (`pairsEquiv`), and the merge at the
pairs. The copy at a point `c` is the copy of the list of its new codes at the pairs of their places (Section 15).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.CTY Notation.FExtY Notation.FSidesY Notation.FVacY
  Notation.FObjY Notation.LObjY

section Frame

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

/-- **The new codes `ts` at the position pairs `cs`**, in the order of the list. -/
def codesAtPairs (ts : List N.τ) : (Fin ts.length → PositionPair S.outer Y.O) → List (N.τ × PositionPair S.outer Y.O) :=
  List.rec (motive := fun ts : List N.τ => (Fin ts.length → PositionPair S.outer Y.O) → List (N.τ × PositionPair
      S.outer Y.O))
    (fun _ => []) (fun t _ r cs => (t, cs 0) :: r (fun i => cs i.succ)) ts

/-- The list of new codes at pairs has the length of the list of codes. -/
theorem codesAtPairs_length : ∀ (ts : List N.τ) (cs : Fin ts.length → PositionPair S.outer Y.O),
    (codesAtPairs Y N ts cs).length = ts.length
  | [], _ => rfl
  | _ :: ts, cs => congrArg Nat.succ (codesAtPairs_length ts (fun i => cs i.succ))

/-- The `i`-th entry of the new codes of `ts` at the pairs `cs` is the pair of the `i`-th code and the `i`-th pair. -/
theorem codesAtPairs_getElem : ∀ (ts : List N.τ) (cs : Fin ts.length → PositionPair S.outer Y.O) (i : ℕ)
    (h : i < (codesAtPairs Y N ts cs).length),
    (codesAtPairs Y N ts cs)[i] = (ts[i]'(codesAtPairs_length Y N ts cs ▸ h), cs ⟨i, codesAtPairs_length Y N ts cs ▸ h⟩)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: ts, cs, i + 1, h => codesAtPairs_getElem ts (fun j => cs j.succ) i (Nat.lt_of_succ_lt_succ h)

/-- The new codes of a list of functions at the pairs of a function, read on the list. -/
theorem codesAtPairs_ofFn {n : ℕ} (f : Fin n → N.τ) (g : Fin n → PositionPair S.outer Y.O) :
    codesAtPairs Y N (List.ofFn f) (fun i => g (Fin.cast List.length_ofFn i)) = List.ofFn fun i => (f i, g i) := by
  apply List.ext_getElem
  · rw [codesAtPairs_length, List.length_ofFn, List.length_ofFn]
  · intro i h1 h2
    rw [codesAtPairs_getElem, List.getElem_ofFn, List.getElem_ofFn]
    rfl

/-- **The new points at the pairs `c` are the new codes at the pairs of their places.** -/
theorem newPairs_eq_codesAtPairs (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    newPairs Y N c = codesAtPairs Y N (FrameChain.newSorts S.outer N.G N.mixed Cd)
      (fun i => c (FrameChain.newPlaces S.outer N.G N.mixed Cd i)) :=
  (codesAtPairs_ofFn Y N (fun i => (FrameChain.newPoint S.outer N.G N.mixed Cd i).1)
    (fun i => c (FrameChain.newPoint S.outer N.G N.mixed Cd i))).symm

/-- The type of the identification of the coordinates of the copy word of `ts` at `cs` with the regrouped word. -/
abbrev PairsEquivTy (ts : List N.τ) : Type :=
  ∀ cs : Fin ts.length → PositionPair S.outer Y.O, Fine.wordTy (YB) (copyBase Y (copyCellWord Y Sw (codesAtPairs Y N ts
      cs))) ≃
    (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts))

/-- The identification for a list with one more code in front. -/
def pairsEquivCons (t : N.τ) (ts : List N.τ) (e : PairsEquivTy Y N Sw ts) : PairsEquivTy Y N Sw (t :: ts) :=
  fun cs => (copyAppendEquiv Y (cellWordAtPair Y.M Y.O (cs 0) (Sw t))
    (copyCellWord Y Sw (codesAtPairs Y N ts (fun i => cs i.succ)))).trans
    ((copyBaseEquiv Y (cs 0) (Sw t)).prodCongr (e (fun i => cs i.succ)))

/-- **The coordinates of the base word of the copy word of `ts` at `cs`** are those of the cell words of the codes
side by side. -/
def pairsEquiv (ts : List N.τ) : PairsEquivTy Y N Sw ts :=
  List.rec (motive := PairsEquivTy Y N Sw) (fun _ => Equiv.cast (congrArg (Fine.wordTy (YB)) (copyBase_nil Y Sw)))
    (fun t ts e => pairsEquivCons Y N Sw t ts e) ts

/-- Pairs with the same first entry and heterogeneously equal second entries are heterogeneously equal. -/
theorem prodMk_heq {A T₁ T₂ : Type} (a : A) {b : T₁} {b' : T₂} (h : HEq b b') : HEq (a, b) (a, b') := by
  cases h
  rfl

/-- The identification of the coordinates of the copy word of a list read at `codesAtPairs` is `pairsEquiv`. -/
theorem copyWordEquiv_codesAtPairs : ∀ (ts : List N.τ) (cs : Fin ts.length → PositionPair S.outer Y.O)
    (y : Fine.wordTy (YB) (copyBase Y (copyCellWord Y Sw (codesAtPairs Y N ts cs)))),
    HEq (copyWordEquiv Y Sw (codesAtPairs Y N ts cs) y) (pairsEquiv Y N Sw ts cs y)
  | [], _, _ => HEq.rfl
  | t :: ts, cs, y =>
    prodMk_heq _ (copyWordEquiv_codesAtPairs ts (fun i => cs i.succ)
      ((copyAppendEquiv Y (cellWordAtPair Y.M Y.O (cs 0) (Sw t))
        (copyCellWord Y Sw (codesAtPairs Y N ts (fun i => cs i.succ)))) y).2)

/-- **The coordinates of the copy word at `c` read through `pairsEquiv`**: `cellCopyEquiv` at a point is
`pairsEquiv` of the new codes at the pairs of their places at the same point. -/
theorem cellCopyEquiv_eq_pairsEquiv (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (y : Fine.wordTy (YB) (copyBase Y (copyCellWord Y Sw (newPairs Y N c))))
    (y' : Fine.wordTy (YB) (copyBase Y (copyCellWord Y Sw (codesAtPairs Y N (FrameChain.newSorts S.outer N.G N.mixed Cd)
      (fun i => c (FrameChain.newPlaces S.outer N.G N.mixed Cd i))))))
    (hy : HEq y y') :
    cellCopyEquiv Y N Sw c y = pairsEquiv Y N Sw (FrameChain.newSorts S.outer N.G N.mixed Cd)
      (fun i => c (FrameChain.newPlaces S.outer N.G N.mixed Cd i)) y' := by
  have key : ∀ (ps : List (N.τ × PositionPair S.outer Y.O)) (ts : List N.τ)
      (cs : Fin ts.length → PositionPair S.outer Y.O) (h : ps = codesAtPairs Y N ts cs) (hf : ps.map Prod.fst = ts)
      (z : Fine.wordTy (YB) (copyBase Y (copyCellWord Y Sw ps)))
      (z' : Fine.wordTy (YB) (copyBase Y (copyCellWord Y Sw (codesAtPairs Y N ts cs)))) (hz : HEq z z'),
      cast (congrArg (fun l => Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) l)) hf)
        (copyWordEquiv Y Sw ps z) = pairsEquiv Y N Sw ts cs z' := by
    intro ps ts cs h hf z z' hz
    subst h
    obtain rfl := eq_of_heq hz
    exact eq_of_heq ((cast_heq _ _).trans (copyWordEquiv_codesAtPairs Y N Sw ts cs _))
  exact key _ _ _ (newPairs_eq_codesAtPairs Y N c) (newPairs_fst Y N c) y y' hy

/-- The merges of pairs numbered along an equality of lengths. -/
theorem mergeCoordOn_cast {p p' : ℕ} (h : p = p') (c : Fin p' → PositionPair S.outer Y.O) :
    mergeCoordOn S.outer Y.O p (fun i => c (Fin.cast h i)) =
      (mergeCoordOn S.outer Y.O p' c).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((finCongr h).arrowCongr (Equiv.refl _))) id := by
  subst h
  rfl

/-- **The merge of the new points at `c` is the merge of the new codes at the pairs of their places.** -/
theorem mergeCoord_apply_places (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) (a : Fin Y.O.k)
    (f : (Σ t, Cd.X (Sum.inr t)) → S.outer.X false × S.outer.X true) (b : Fin Y.O.k) :
    mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c (a, f) b =
      mergeCoordOn S.outer Y.O (FrameChain.newSorts S.outer N.G N.mixed Cd).length
        (fun i => c (FrameChain.newPlaces S.outer N.G N.mixed Cd i))
        (a, fun i => f (FrameChain.newPlaces S.outer N.G N.mixed Cd i)) b := by
  have h := congrFun (congrFun (mergeCoordOn_cast Y (List.length_ofFn (f := fun i =>
    (FrameChain.newPoint S.outer N.G N.mixed Cd i).1)) (c ∘ (Cd).newEnum.symm))
    (a, fun i => f (FrameChain.newPlaces S.outer N.G N.mixed Cd i))) b
  rw [mergeCoord_eq]
  exact h.symm

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
